"""BC warm-start and Two-Sided Self-Play Masked PPO (gamma=1.0, GAE, Opponent Pool)."""

from __future__ import annotations

import concurrent.futures
import copy
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
import torch
import torch.nn.functional as F

from fab_ai.agents.base import GreedyHeuristicBot, RandomBot
from fab_ai.cards.catalog import CardCatalog
from fab_ai.decks.fabrary import DeckDefinition
from fab_ai.encoding.history import HistoryTracker
from fab_ai.encoding.state import EncodedObservation, StateEncoder
from fab_ai.env.backend import DEFAULT_SERVER_BIN, SessionConfig, StepResult, SubprocessFabBackend
from fab_ai.env.vec_env import VectorizedFabEnv
from fab_ai.model.network import FabPolicyValueNet, ModelConfig


@dataclass(slots=True)
class Transition:
    """One player-perspective decision transition."""

    obs: EncodedObservation
    action: int
    log_prob: float
    value: float
    reward: float = 0.0
    terminal_outcome: float = 0.0
    done: bool = False
    final_life_diff: float = 0.0
    remaining_turns: float = 0.0
    oracle: np.ndarray | None = None


@dataclass(slots=True)
class PPOConfig:
    """Hyperparameters for Masked PPO (gamma=1.0 per docs/design.md §7.1)."""

    gamma: float = 1.0
    gae_lambda: float = 0.99
    clip_eps: float = 0.2
    lr: float = 3e-4
    weight_decay: float = 1e-4
    max_grad_norm: float = 0.5
    value_coef: float = 0.5
    aux_coef: float = 0.1
    entropy_coef: float = 0.01
    kl_coef: float = 0.002  # gentle soft KL anchor to BC policy
    ppo_epochs: int = 3
    minibatch_size: int = 256
    truncation_penalty: float = -0.1
    rollback_penalty: float = -0.05
    zero_def_block_penalty: float = -0.035
    overblock_penalty: float = -0.025


def _stack_obs(
    obs_list: list[EncodedObservation], device: torch.device
) -> tuple[torch.Tensor, ...]:
    g = torch.from_numpy(np.stack([o.global_vec for o in obs_list])).to(device)
    cids = torch.from_numpy(np.stack([o.entity_card_ids for o in obs_list])).long().to(device)
    ef = torch.from_numpy(np.stack([o.entity_state_feats for o in obs_list])).to(device)
    em = torch.from_numpy(np.stack([o.entity_mask for o in obs_list])).to(device)
    ak = torch.from_numpy(np.stack([o.action_kinds for o in obs_list])).long().to(device)
    aos = torch.from_numpy(np.stack([o.action_obj_slots for o in obs_list])).long().to(device)
    ap = torch.from_numpy(np.stack([o.action_params for o in obs_list])).to(device)
    am = torch.from_numpy(np.stack([o.action_mask for o in obs_list])).to(device)
    return g, cids, ef, em, ak, aos, ap, am


def _stack_oracle(
    batch: list[Transition], device: torch.device
) -> torch.Tensor | None:
    if not batch or batch[0].oracle is None:
        return None
    return torch.from_numpy(np.stack([b.oracle for b in batch if b.oracle is not None])).to(device)


def _compute_gae(
    trajectories: list[list[Transition]], gamma: float, gae_lambda: float
) -> tuple[list[Transition], np.ndarray, np.ndarray]:
    flat: list[Transition] = []
    adv_list: list[float] = []
    ret_list: list[float] = []

    for traj in trajectories:
        if not traj:
            continue
        t_len = len(traj)
        adv = np.zeros(t_len, dtype=np.float32)
        last_gae = 0.0
        for t in reversed(range(t_len)):
            tr = traj[t]
            next_val = 0.0 if (t == t_len - 1 or tr.done) else traj[t + 1].value
            next_non_term = 0.0 if (t == t_len - 1 or tr.done) else 1.0
            delta = tr.reward + gamma * next_val * next_non_term - tr.value
            last_gae = delta + gamma * gae_lambda * next_non_term * last_gae
            adv[t] = last_gae
        rets = adv + np.array([tr.value for tr in traj], dtype=np.float32)
        flat.extend(traj)
        adv_list.extend(adv.tolist())
        ret_list.extend(rets.tolist())

    return flat, np.array(adv_list, dtype=np.float32), np.array(ret_list, dtype=np.float32)


def _bc_worker(
    binary: str,
    deck_json: str,
    catalog_path: str,
    num_games: int,
    base_seed: int,
    starting_life: float,
    use_oracle: bool = True,
    teacher_ckpt: str | None = None,
    use_cycle_teacher: bool = False,
) -> list[Transition]:
    torch.set_num_threads(1)
    deck = DeckDefinition.model_validate_json(deck_json)
    cat = CardCatalog.from_json_file(catalog_path)
    enc = StateEncoder(cat, starting_life=starting_life)
    bot = GreedyHeuristicBot(cat)
    teacher_net: FabPolicyValueNet | None = None
    cycle_agents: list[Any] | None = None
    if teacher_ckpt and use_cycle_teacher:
        from fab_ai.agents.cycle_search import CycleLookaheadAgent

        ckpt = torch.load(teacher_ckpt, map_location="cpu", weights_only=False)
        tcfg = ModelConfig.from_dict(ckpt["model_config"])
        c_model = FabPolicyValueNet(tcfg, cat.feature_matrix)
        c_model.load_state_dict(ckpt["model_state_dict"])
        c_model.eval()
        cycle_agents = [
            CycleLookaheadAgent(c_model, enc, device="cpu"),
            CycleLookaheadAgent(c_model, enc, device="cpu"),
        ]
    elif teacher_ckpt:
        ckpt = torch.load(teacher_ckpt, map_location="cpu", weights_only=False)
        tcfg = ModelConfig.from_dict(ckpt["model_config"])
        teacher_net = FabPolicyValueNet(tcfg, cat.feature_matrix)
        teacher_net.load_state_dict(ckpt["model_state_dict"])
        teacher_net.eval()
    cfg = SessionConfig(format=deck.format)
    samples: list[Transition] = []

    with SubprocessFabBackend(binary) as backend:
        backend.register_matchup(0, deck, deck, cfg)
        for g in range(num_games):
            hist = HistoryTracker(cat)
            if cycle_agents is not None:
                cycle_agents[0].on_game_start()
                cycle_agents[1].on_game_start()
            res = backend.reset(0, 0, base_seed + g, include_view=True, include_oracle=use_oracle)
            seat_steps: list[list[tuple[EncodedObservation, np.ndarray | None, int, int]]] = [[], []]
            final_life = [0.0, 0.0]

            while not res.done:
                view = res.view or {}
                zones = view.get("zones") or {}
                actor = res.active_actor if res.active_actor is not None else 0
                dc_self = int((zones.get("self_deck") or {}).get("count", 0))
                dc_opp = int((zones.get("opp_deck") or {}).get("count", 0))
                deck_counts = (dc_self, dc_opp) if actor == 0 else (dc_opp, dc_self)
                hist.update(res.events, deck_counts=deck_counts)

                obs = enc.encode(res, hist)
                oracle = enc.encode_oracle(res) if use_oracle else None
                if cycle_agents is not None:
                    act_idx = cycle_agents[actor].select_action_with_backend(backend, 0, res, hist)
                elif teacher_net is not None:
                    with torch.inference_mode():
                        obs_t = _stack_obs([obs], torch.device("cpu"))
                        logits, _, _, _ = teacher_net(*obs_t)
                        # Slight temperature sampling (T=0.45) for diverse strong trajectories
                        dist = torch.distributions.Categorical(logits=logits[0] / 0.45)
                        act_idx = int(dist.sample().item())
                else:
                    act_idx = bot.select_action(res, hist)

                pre_c = view.get("combat")
                pre_atk = int(pre_c.get("attack_power") or 0) if isinstance(pre_c, dict) else 0
                pre_tot_d = int(pre_c.get("total_defense") or 0) if isinstance(pre_c, dict) else 0
                chosen_kind = (
                    str(res.legal_actions[act_idx].get("kind", ""))
                    if act_idx < len(res.legal_actions)
                    else ""
                )
                prev_num_actions = res.num_actions
                prev_turn = res.turn

                final_life[actor] = float(view.get("self_life", 0))
                final_life[1 - actor] = float(view.get("opp_life", 0))
                res = backend.step(0, act_idx, include_view=True, include_oracle=use_oracle)

                # Filter Lean-verified No-Ops (rollbacks, overblocks, 0-def defend clicks) from BC!
                is_noop = bool(res.rolled_back)
                if not is_noop and chosen_kind == "defend_card":
                    if pre_atk > 0 and pre_tot_d >= pre_atk:
                        is_noop = True
                    else:
                        post_c = (res.view or {}).get("combat")
                        if (
                            isinstance(post_c, dict)
                            and post_c.get("step") == "defend"
                            and int(post_c.get("total_defense") or 0) <= pre_tot_d
                            and not res.events
                        ):
                            is_noop = True

                if prev_num_actions > 1 and not is_noop:
                    seat_steps[actor].append((obs, oracle, act_idx, prev_turn))

            end_turn = res.turn
            for seat in (0, 1):
                if res.truncated:
                    r = 0.0
                elif res.winner == seat:
                    r = 1.0
                elif res.winner == (1 - seat):
                    r = -1.0
                else:
                    r = 0.0
                life_diff = (final_life[seat] - final_life[1 - seat]) / max(starting_life, 1.0)
                for obs, oracle, act_idx, turn in seat_steps[seat]:
                    samples.append(
                        Transition(
                            obs=obs,
                            action=act_idx,
                            log_prob=0.0,
                            value=r,
                            reward=r,
                            done=True,
                            final_life_diff=life_diff,
                            remaining_turns=max(0, end_turn - turn) / 20.0,
                            oracle=oracle,
                        )
                    )
    return samples


def collect_bc_dataset(
    deck: DeckDefinition,
    catalog_path: str | Path,
    *,
    num_games: int = 80,
    workers: int = 8,
    base_seed: int = 50_000,
    binary: str | Path = DEFAULT_SERVER_BIN,
    starting_life: float = 19.0,
    use_oracle: bool = True,
    teacher_ckpt: str | Path | None = None,
    use_cycle_teacher: bool = False,
) -> list[Transition]:
    """Collect Behavioral Cloning dataset from `GreedyHeuristicBot`, neural, or CycleLookahead mirrors."""
    deck_json = deck.model_dump_json()
    w = max(1, min(workers, num_games))
    per_w = [num_games // w + (1 if i < num_games % w else 0) for i in range(w)]
    out: list[Transition] = []
    teacher_str = str(teacher_ckpt) if teacher_ckpt is not None else None
    with concurrent.futures.ProcessPoolExecutor(max_workers=w) as ex:
        futs = []
        off = 0
        for n in per_w:
            if n > 0:
                futs.append(
                    ex.submit(
                        _bc_worker,
                        str(binary),
                        deck_json,
                        str(catalog_path),
                        n,
                        base_seed + off,
                        starting_life,
                        use_oracle,
                        teacher_str,
                        use_cycle_teacher,
                    )
                )
                off += n
        for fut in futs:
            out.extend(fut.result())
    return out


def train_bc(
    model: FabPolicyValueNet,
    dataset: list[Transition],
    *,
    device: torch.device,
    epochs: int = 8,
    batch_size: int = 256,
    lr: float = 1e-3,
) -> dict[str, float]:
    """Supervised warm-start of Actor logits, Public Value, and Auxiliary heads."""
    model.to(device)
    model.train()
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    n = len(dataset)
    rng = np.random.default_rng(0)
    last_metrics: dict[str, float] = {}

    for ep in range(epochs):
        perm = rng.permutation(n)
        tot_pi = tot_v = tot_acc = 0.0
        batches = 0
        for start in range(0, n, batch_size):
            idxs = perm[start : start + batch_size]
            batch = [dataset[int(i)] for i in idxs]
            obs_t = _stack_obs([b.obs for b in batch], device)
            oracle_t = _stack_oracle(batch, device) if model.config.oracle_dim > 0 else None
            acts = torch.tensor([b.action for b in batch], dtype=torch.long, device=device)
            vals = torch.tensor([b.value for b in batch], dtype=torch.float32, device=device)
            aux_t = torch.tensor(
                [[b.final_life_diff, b.remaining_turns] for b in batch],
                dtype=torch.float32,
                device=device,
            )

            logits, value, pub_value, aux_pred = model(*obs_t, oracle_vec=oracle_t)
            loss_pi = F.cross_entropy(logits, acts)
            loss_v = F.mse_loss(value, vals)
            if oracle_t is not None and model.oracle_value_head is not None:
                loss_v = 0.5 * (loss_v + F.mse_loss(pub_value, vals))
            loss_aux = F.mse_loss(aux_pred, aux_t)
            loss = loss_pi + 0.5 * loss_v + 0.1 * loss_aux

            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            opt.step()

            acc = float((logits.argmax(dim=-1) == acts).float().mean().item())
            tot_pi += float(loss_pi.item())
            tot_v += float(loss_v.item())
            tot_acc += acc
            batches += 1

        last_metrics = {
            "bc_epoch": float(ep + 1),
            "bc_pi_loss": tot_pi / max(batches, 1),
            "bc_v_loss": tot_v / max(batches, 1),
            "bc_acc": tot_acc / max(batches, 1),
        }
    return last_metrics


def _rollout_worker(
    binary: str,
    deck_json: str,
    catalog_path: str,
    model_config_dict: dict[str, Any],
    learner_state_dict: dict[str, torch.Tensor],
    opp_mode: str,  # "self" | "heuristic" | "snapshot" | "ckpt" | "random"
    opp_state_dict: dict[str, torch.Tensor] | None,
    opp_model_config_dict: dict[str, Any] | None,
    num_games: int,
    base_seed: int,
    starting_life: float,
    truncation_penalty: float,
    rollback_penalty: float = -0.05,
    zero_def_block_penalty: float = -0.035,
    overblock_penalty: float = -0.025,
) -> tuple[list[list[Transition]], dict[str, int]]:
    torch.set_num_threads(1)
    deck = DeckDefinition.model_validate_json(deck_json)
    cat = CardCatalog.from_json_file(catalog_path)
    enc = StateEncoder(cat, starting_life=starting_life)
    cfg = SessionConfig(format=deck.format)

    mcfg = ModelConfig.from_dict(model_config_dict)
    use_oracle = mcfg.oracle_dim > 0
    learner = FabPolicyValueNet(mcfg, cat.feature_matrix)
    learner.load_state_dict(learner_state_dict)
    learner.eval()

    opp_net: FabPolicyValueNet | None = None
    if opp_mode in ("snapshot", "ckpt") and opp_state_dict is not None:
        ocfg = (
            ModelConfig.from_dict(opp_model_config_dict)
            if opp_model_config_dict is not None
            else mcfg
        )
        opp_net = FabPolicyValueNet(ocfg, cat.feature_matrix)
        opp_net.load_state_dict(opp_state_dict)
        opp_net.eval()
    heuristic = GreedyHeuristicBot(cat) if opp_mode == "heuristic" else None
    rand_bot = RandomBot(seed=base_seed ^ 0x9999) if opp_mode == "random" else None

    all_trajs: list[list[Transition]] = []
    stats = {"games": 0, "learner_wins": 0, "learner_losses": 0, "draws": 0, "truncated": 0}

    with SubprocessFabBackend(binary) as backend:
        backend.register_matchup(0, deck, deck, cfg)
        for g in range(num_games):
            seed = base_seed + g
            learner_seat = g % 2  # Alternate Seat 0 / Seat 1 for balance
            hist = HistoryTracker(cat)
            res = backend.reset(0, 0, seed, include_view=True, include_oracle=use_oracle)
            trajs: list[list[Transition]] = [[], []]
            turns_recorded: list[list[int]] = [[], []]
            final_life = [0.0, 0.0]

            while not res.done:
                view = res.view or {}
                zones = view.get("zones") or {}
                actor = res.active_actor if res.active_actor is not None else 0
                dc_self = int((zones.get("self_deck") or {}).get("count", 0))
                dc_opp = int((zones.get("opp_deck") or {}).get("count", 0))
                deck_counts = (dc_self, dc_opp) if actor == 0 else (dc_opp, dc_self)
                hist.update(res.events, deck_counts=deck_counts)

                is_learner_turn = (opp_mode == "self") or (actor == learner_seat)
                recorded_tr: Transition | None = None
                chosen_kind = ""
                pre_combat = view.get("combat")
                pre_atk = int(pre_combat.get("attack_power") or 0) if isinstance(pre_combat, dict) else 0
                pre_tot_d = int(pre_combat.get("total_defense") or 0) if isinstance(pre_combat, dict) else 0

                if is_learner_turn:
                    if res.num_actions <= 1:
                        act_idx = 0
                    else:
                        obs = enc.encode(res, hist)
                        oracle = enc.encode_oracle(res) if use_oracle else None
                        with torch.inference_mode():
                            obs_t = _stack_obs([obs], torch.device("cpu"))
                            oracle_t = (
                                torch.from_numpy(oracle[None, :]) if oracle is not None else None
                            )
                            logits, val, _, _ = learner(*obs_t, oracle_vec=oracle_t)
                            dist = torch.distributions.Categorical(logits=logits[0])
                            act_t = dist.sample()
                            act_idx = int(act_t.item())
                            lp = float(dist.log_prob(act_t).item())
                            v_est = float(val[0].item())
                        chosen_kind = str(res.legal_actions[act_idx].get("kind", ""))
                        recorded_tr = Transition(
                            obs=obs,
                            action=act_idx,
                            log_prob=lp,
                            value=v_est,
                            oracle=oracle,
                        )
                        trajs[actor].append(recorded_tr)
                        turns_recorded[actor].append(res.turn)
                elif opp_mode == "heuristic" and heuristic is not None:
                    act_idx = heuristic.select_action(res, hist)
                elif opp_mode in ("snapshot", "ckpt") and opp_net is not None:
                    obs = enc.encode(res, hist)
                    with torch.inference_mode():
                        obs_t = _stack_obs([obs], torch.device("cpu"))
                        logits, _, _, _ = opp_net(*obs_t)
                        if opp_mode == "ckpt":
                            # Spar against strong opponent with sharp low-temp play (T=0.35)
                            dist = torch.distributions.Categorical(logits=logits[0] / 0.35)
                        else:
                            dist = torch.distributions.Categorical(logits=logits[0])
                        act_idx = int(dist.sample().item())
                else:
                    assert rand_bot is not None
                    act_idx = rand_bot.select_action(res, hist)

                final_life[actor] = float(view.get("self_life", 0))
                final_life[1 - actor] = float(view.get("opp_life", 0))
                res = backend.step(0, act_idx, include_view=True, include_oracle=use_oracle)

                # Pure No-Op shaping penalties (zero strategic bias; Lean-verified wasted clicks)
                if recorded_tr is not None:
                    if res.rolled_back:
                        recorded_tr.reward += rollback_penalty
                    elif chosen_kind == "defend_card":
                        if pre_atk > 0 and pre_tot_d >= pre_atk:
                            recorded_tr.reward += overblock_penalty
                        else:
                            post_c = (res.view or {}).get("combat")
                            if isinstance(post_c, dict) and post_c.get("step") == "defend":
                                post_tot_d = int(post_c.get("total_defense") or 0)
                                if post_tot_d <= pre_tot_d and not res.events:
                                    recorded_tr.reward += zero_def_block_penalty

            stats["games"] += 1
            if res.truncated:
                stats["truncated"] += 1
            elif opp_mode != "self":
                if res.winner == learner_seat:
                    stats["learner_wins"] += 1
                elif res.winner == (1 - learner_seat):
                    stats["learner_losses"] += 1
                else:
                    stats["draws"] += 1

            # Attach terminal rewards to each learner seat's LAST decision (even if ended on opp turn)
            end_turn = res.turn
            seats_to_keep = (0, 1) if opp_mode == "self" else (learner_seat,)
            for seat in seats_to_keep:
                tr_list = trajs[seat]
                if not tr_list:
                    continue
                if res.truncated:
                    r = truncation_penalty
                elif res.winner == seat:
                    r = 1.0
                elif res.winner == (1 - seat):
                    r = -1.0
                else:
                    r = 0.0
                tr_list[-1].reward += r
                tr_list[-1].done = True
                life_diff = (final_life[seat] - final_life[1 - seat]) / max(starting_life, 1.0)
                for tr, t_turn in zip(tr_list, turns_recorded[seat], strict=True):
                    tr.terminal_outcome = r
                    tr.final_life_diff = life_diff
                    tr.remaining_turns = max(0, end_turn - t_turn) / 20.0
                all_trajs.append(tr_list)

    return all_trajs, stats


class PPOTrainer:
    """Orchestrates parallel rollout collection and Masked PPO updates on MPS/CUDA/CPU."""

    def __init__(
        self,
        model: FabPolicyValueNet,
        *,
        device: torch.device,
        config: PPOConfig | None = None,
        ref_model: FabPolicyValueNet | None = None,
    ) -> None:
        self.model = model.to(device)
        self.device = device
        self.cfg = config or PPOConfig()
        self.optimizer = torch.optim.AdamW(
            self.model.parameters(),
            lr=self.cfg.lr,
            weight_decay=self.cfg.weight_decay,
        )
        self.ref_model: FabPolicyValueNet | None = None
        if ref_model is not None:
            self.ref_model = copy.deepcopy(ref_model).to(device)
            self.ref_model.eval()
            for p in self.ref_model.parameters():
                p.requires_grad_(False)

    def set_lr(self, lr: float) -> None:
        for group in self.optimizer.param_groups:
            group["lr"] = lr

    def collect_rollouts(
        self,
        deck: DeckDefinition,
        catalog_path: str | Path,
        *,
        total_games: int,
        workers: int,
        base_seed: int,
        opp_schedule: list[tuple[str, dict[str, torch.Tensor] | None] | tuple[str, dict[str, torch.Tensor] | None, dict[str, Any] | None]],
        binary: str | Path = DEFAULT_SERVER_BIN,
        starting_life: float = 19.0,
    ) -> tuple[list[list[Transition]], dict[str, int], float]:
        t0 = time.perf_counter()
        deck_json = deck.model_dump_json()
        learner_sd = {k: v.detach().cpu() for k, v in self.model.state_dict().items()}
        mcfg_dict = self.model.config.to_dict()

        w = max(1, min(workers, total_games))
        per_w = [total_games // w + (1 if i < total_games % w else 0) for i in range(w)]
        trajs: list[list[Transition]] = []
        agg_stats = {"games": 0, "learner_wins": 0, "learner_losses": 0, "draws": 0, "truncated": 0}

        with concurrent.futures.ProcessPoolExecutor(max_workers=w) as ex:
            futs = []
            off = 0
            for wi, n in enumerate(per_w):
                if n <= 0:
                    continue
                entry = opp_schedule[wi % len(opp_schedule)]
                opp_mode = entry[0]
                opp_sd = entry[1]
                opp_cfg = entry[2] if len(entry) >= 3 else None
                futs.append(
                    ex.submit(
                        _rollout_worker,
                        str(binary),
                        deck_json,
                        str(catalog_path),
                        mcfg_dict,
                        learner_sd,
                        opp_mode,
                        opp_sd,
                        opp_cfg,
                        n,
                        base_seed + off,
                        starting_life,
                        self.cfg.truncation_penalty,
                        self.cfg.rollback_penalty,
                        self.cfg.zero_def_block_penalty,
                        self.cfg.overblock_penalty,
                    )
                )
                off += n
            for fut in futs:
                w_trajs, w_stats = fut.result()
                trajs.extend(w_trajs)
                for k in agg_stats:
                    agg_stats[k] += w_stats[k]

        return trajs, agg_stats, time.perf_counter() - t0

    def collect_rollouts_batched(
        self,
        vec_env: VectorizedFabEnv,
        catalog: CardCatalog,
        *,
        total_games: int,
        base_seed: int,
        opp_slots: list[tuple[str, FabPolicyValueNet | None]],
        starting_life: float = 20.0,
        learner_seat: int | None = None,
    ) -> tuple[list[list[Transition]], dict[str, int], float]:
        """High-throughput Idea 2 rollout: asynchronous dynamic batching across `W` persistent Lean workers.

        Uses `FIRST_COMPLETED` so fast Apple Silicon P-cores never stall waiting on E-cores or
        long combat-close steps, while batching ready observations into a single MPS/GPU pass per wakeup.
        """
        t0 = time.perf_counter()
        enc = StateEncoder(catalog, starting_life=starting_life)
        for _, m in opp_slots:
            if m is not None:
                m.eval()
        heuristic = GreedyHeuristicBot(catalog)
        use_oracle = self.model.config.oracle_dim > 0
        self.model.eval()

        next_game_idx = 0

        # Per-env live state
        env_hist: dict[int, HistoryTracker] = {}
        env_mode: dict[int, str] = {}
        env_opp_net: dict[int, FabPolicyValueNet | None] = {}
        env_learner_seat: dict[int, int] = {}
        env_trajs: dict[int, list[list[Transition]]] = {}
        env_turns: dict[int, list[list[int]]] = {}
        env_life: dict[int, list[float]] = {}
        pre_meta: dict[int, tuple[int, Transition | None, str, int, int]] = {}

        def _init_slot(e_idx: int) -> int | None:
            nonlocal next_game_idx
            if next_game_idx >= total_games:
                pre_meta.pop(e_idx, None)
                return None
            g_id = next_game_idx
            next_game_idx += 1
            mode, opp_m = opp_slots[g_id % len(opp_slots)]
            env_mode[e_idx] = mode
            env_opp_net[e_idx] = opp_m
            env_learner_seat[e_idx] = g_id % 2 if learner_seat is None else learner_seat
            env_hist[e_idx] = HistoryTracker(catalog)
            env_trajs[e_idx] = [[], []]
            env_turns[e_idx] = [[], []]
            env_life[e_idx] = [starting_life, starting_life]
            pre_meta.pop(e_idx, None)
            return base_seed + g_id

        # Kick off initial resets asynchronously across all workers
        pending: set[concurrent.futures.Future[tuple[int, list[tuple[int, StepResult]]]]] = set()
        for w_idx in range(vec_env.num_workers):
            r_items: list[tuple[int, int]] = []
            for e_idx in vec_env.worker_env_indices(w_idx):
                sd = _init_slot(e_idx)
                if sd is not None:
                    r_items.append((e_idx, sd))
            if r_items:
                pending.add(
                    vec_env.submit_worker_tick(
                        w_idx,
                        step_items=[],
                        reset_items=r_items,
                        include_view=True,
                        include_oracle=use_oracle,
                    )
                )

        all_trajs: list[list[Transition]] = []
        stats = {"games": 0, "learner_wins": 0, "learner_losses": 0, "draws": 0, "truncated": 0}

        while pending:
            done_futs, pending = concurrent.futures.wait(
                pending, return_when=concurrent.futures.FIRST_COMPLETED
            )

            ready_by_worker: dict[int, list[tuple[int, StepResult]]] = {}
            reset_by_worker: dict[int, list[tuple[int, int]]] = {}

            # 1. Process step results from completed worker(s): apply shaping, finalize done games
            for fut in done_futs:
                w_idx, items = fut.result()
                live_items: list[tuple[int, StepResult]] = []
                w_resets: list[tuple[int, int]] = []
                for e_idx, nxt in items:
                    pm = pre_meta.pop(e_idx, None)
                    if pm is not None and pm[1] is not None:
                        _, tr, chosen_kind, pre_atk, pre_tot_d = pm
                        if nxt.rolled_back:
                            tr.reward += self.cfg.rollback_penalty
                        elif chosen_kind == "defend_card":
                            if pre_atk > 0 and pre_tot_d >= pre_atk:
                                tr.reward += self.cfg.overblock_penalty
                            else:
                                post_c = (nxt.view or {}).get("combat")
                                if (
                                    isinstance(post_c, dict)
                                    and post_c.get("step") == "defend"
                                    and int(post_c.get("total_defense") or 0) <= pre_tot_d
                                    and not nxt.events
                                ):
                                    tr.reward += self.cfg.zero_def_block_penalty

                    if nxt.done:
                        stats["games"] += 1
                        mode = env_mode[e_idx]
                        l_seat = env_learner_seat[e_idx]
                        if nxt.truncated:
                            stats["truncated"] += 1
                        elif mode != "self":
                            if nxt.winner == l_seat:
                                stats["learner_wins"] += 1
                            elif nxt.winner == (1 - l_seat):
                                stats["learner_losses"] += 1
                            else:
                                stats["draws"] += 1

                        end_turn = nxt.turn
                        seats_to_keep = (0, 1) if mode == "self" else (l_seat,)
                        for seat in seats_to_keep:
                            tr_list = env_trajs[e_idx][seat]
                            if not tr_list:
                                continue
                            if nxt.truncated:
                                r = self.cfg.truncation_penalty
                            elif nxt.winner == seat:
                                r = 1.0
                            elif nxt.winner == (1 - seat):
                                r = -1.0
                            else:
                                r = 0.0
                            tr_list[-1].reward += r
                            tr_list[-1].done = True
                            ldiff = (env_life[e_idx][seat] - env_life[e_idx][1 - seat]) / max(
                                starting_life, 1.0
                            )
                            for tr_item, t_turn in zip(
                                tr_list, env_turns[e_idx][seat], strict=True
                            ):
                                tr_item.terminal_outcome = r
                                tr_item.final_life_diff = ldiff
                                tr_item.remaining_turns = max(0, end_turn - t_turn) / 20.0
                            all_trajs.append(tr_list)

                        sd = _init_slot(e_idx)
                        if sd is not None:
                            w_resets.append((e_idx, sd))
                    else:
                        live_items.append((e_idx, nxt))

                if live_items:
                    ready_by_worker[w_idx] = live_items
                if w_resets:
                    reset_by_worker[w_idx] = w_resets

            # 2. Partition all live ready envs into batched learner, batched opp models, and heuristic/forced
            learner_batch: list[tuple[int, int, StepResult, EncodedObservation, np.ndarray | None]] = []
            opp_batches: dict[int, tuple[FabPolicyValueNet, float, list[tuple[int, EncodedObservation]]]] = {}
            chosen_actions: dict[int, int] = {}

            for live_items in ready_by_worker.values():
                for e_idx, res in live_items:
                    view = res.view or {}
                    zones = view.get("zones") or {}
                    actor = res.active_actor if res.active_actor is not None else 0
                    dc_s = int((zones.get("self_deck") or {}).get("count", 0))
                    dc_o = int((zones.get("opp_deck") or {}).get("count", 0))
                    env_hist[e_idx].update(
                        res.events, deck_counts=(dc_s, dc_o) if actor == 0 else (dc_o, dc_s)
                    )
                    env_life[e_idx][actor] = float(view.get("self_life", 0))
                    env_life[e_idx][1 - actor] = float(view.get("opp_life", 0))

                    mode = env_mode[e_idx]
                    is_learner = (mode == "self") or (actor == env_learner_seat[e_idx])
                    if res.num_actions <= 1:
                        chosen_actions[e_idx] = 0
                        continue

                    if is_learner:
                        obs = enc.encode(res, env_hist[e_idx])
                        oracle = enc.encode_oracle(res) if use_oracle else None
                        learner_batch.append((e_idx, actor, res, obs, oracle))
                    elif mode == "heuristic":
                        chosen_actions[e_idx] = heuristic.select_action(res, env_hist[e_idx])
                    else:
                        opp_m = env_opp_net[e_idx]
                        if opp_m is None:
                            chosen_actions[e_idx] = heuristic.select_action(res, env_hist[e_idx])
                        else:
                            obs = enc.encode(res, env_hist[e_idx])
                            temp = 0.35 if mode == "ckpt" else 1.0
                            key = id(opp_m)
                            if key not in opp_batches:
                                opp_batches[key] = (opp_m, temp, [])
                            opp_batches[key][2].append((e_idx, obs))

            # 3. Single batched GPU/MPS forward pass for all ready learner slots
            if learner_batch:
                obs_t = _stack_obs([x[3] for x in learner_batch], self.device)
                oracle_t = (
                    torch.from_numpy(
                        np.stack([x[4] for x in learner_batch if x[4] is not None])
                    ).to(self.device)
                    if use_oracle
                    else None
                )
                with torch.inference_mode():
                    logits, vals, _, _ = self.model(*obs_t, oracle_vec=oracle_t)
                    dist = torch.distributions.Categorical(logits=logits)
                    acts_t = dist.sample()
                    lps_t = dist.log_prob(acts_t)
                    acts_np = acts_t.cpu().numpy()
                    lps_np = lps_t.cpu().numpy()
                    vals_np = vals.cpu().numpy()

                for bi, (e_idx, actor, res, obs, oracle) in enumerate(learner_batch):
                    act_idx = int(acts_np[bi])
                    chosen_actions[e_idx] = act_idx
                    pre_c = (res.view or {}).get("combat")
                    pre_atk = int(pre_c.get("attack_power") or 0) if isinstance(pre_c, dict) else 0
                    pre_tot_d = int(pre_c.get("total_defense") or 0) if isinstance(pre_c, dict) else 0
                    chosen_kind = (
                        str(res.legal_actions[act_idx].get("kind", ""))
                        if act_idx < len(res.legal_actions)
                        else ""
                    )
                    tr = Transition(
                        obs=obs,
                        action=act_idx,
                        log_prob=float(lps_np[bi]),
                        value=float(vals_np[bi]),
                        oracle=oracle,
                    )
                    env_trajs[e_idx][actor].append(tr)
                    env_turns[e_idx][actor].append(res.turn)
                    pre_meta[e_idx] = (actor, tr, chosen_kind, pre_atk, pre_tot_d)

            # 4. Single batched GPU/MPS forward pass per unique opponent model
            for opp_m, temp, items in opp_batches.values():
                obs_t = _stack_obs([x[1] for x in items], self.device)
                with torch.inference_mode():
                    logits, _, _, _ = opp_m(*obs_t)
                    dist = torch.distributions.Categorical(logits=logits / temp)
                    acts_np = dist.sample().cpu().numpy()
                for bi, (e_idx, _) in enumerate(items):
                    chosen_actions[e_idx] = int(acts_np[bi])

            # 5. Re-dispatch ONLY the workers that just finished (zero cross-worker barrier!)
            workers_to_submit = set(ready_by_worker.keys()) | set(reset_by_worker.keys())
            for w_idx in workers_to_submit:
                s_items = [
                    (e_idx, chosen_actions[e_idx])
                    for e_idx, _ in ready_by_worker.get(w_idx, [])
                ]
                r_items = reset_by_worker.get(w_idx, [])
                if s_items or r_items:
                    pending.add(
                        vec_env.submit_worker_tick(
                            w_idx,
                            step_items=s_items,
                            reset_items=r_items,
                            include_view=True,
                            include_oracle=use_oracle,
                        )
                    )

        return all_trajs, stats, time.perf_counter() - t0

    def update(
        self,
        trajectories: list[list[Transition]],
        *,
        expert_transitions: list[Transition] | None = None,
        expert_coef: float = 0.0,
    ) -> dict[str, float]:
        flat, adv, rets = _compute_gae(trajectories, self.cfg.gamma, self.cfg.gae_lambda)
        n = len(flat)
        if n == 0:
            return {"steps": 0.0}

        adv_norm = (adv - adv.mean()) / (adv.std() + 1e-8)
        self.model.train()
        rng = np.random.default_rng()

        tot_pi = tot_v = tot_ent = tot_kl = 0.0
        updates = 0

        for _ in range(self.cfg.ppo_epochs):
            perm = rng.permutation(n)
            for start in range(0, n, self.cfg.minibatch_size):
                idxs = perm[start : start + self.cfg.minibatch_size]
                batch = [flat[int(i)] for i in idxs]
                obs_t = _stack_obs([b.obs for b in batch], self.device)
                oracle_t = (
                    _stack_oracle(batch, self.device) if self.model.config.oracle_dim > 0 else None
                )
                acts = torch.tensor([b.action for b in batch], dtype=torch.long, device=self.device)
                old_lp = torch.tensor([b.log_prob for b in batch], dtype=torch.float32, device=self.device)
                b_adv = torch.from_numpy(adv_norm[idxs]).to(self.device)
                b_ret = torch.from_numpy(rets[idxs]).to(self.device)
                b_term = torch.tensor(
                    [b.terminal_outcome for b in batch], dtype=torch.float32, device=self.device
                )
                aux_t = torch.tensor(
                    [[b.final_life_diff, b.remaining_turns] for b in batch],
                    dtype=torch.float32,
                    device=self.device,
                )

                logits, value, pub_value, aux_pred = self.model(*obs_t, oracle_vec=oracle_t)
                dist = torch.distributions.Categorical(logits=logits)
                new_lp = dist.log_prob(acts)

                # Only count policy/entropy/KL over genuine multi-choice decisions
                multi_f = (obs_t[-1].sum(dim=-1) > 1).float()
                multi_denom = multi_f.sum().clamp_min(1.0)
                ent = (dist.entropy() * multi_f).sum() / multi_denom

                ratio = torch.exp(new_lp - old_lp)
                surr1 = ratio * b_adv
                surr2 = torch.clamp(ratio, 1.0 - self.cfg.clip_eps, 1.0 + self.cfg.clip_eps) * b_adv
                loss_pi = -(torch.min(surr1, surr2) * multi_f).sum() / multi_denom

                loss_v = F.mse_loss(value, b_ret)
                if oracle_t is not None and self.model.oracle_value_head is not None:
                    # Keep PublicValueHead calibrated to pure terminal win/loss outcome [-1, +1]
                    loss_v = 0.5 * (loss_v + F.mse_loss(pub_value, b_term))
                loss_aux = F.mse_loss(aux_pred, aux_t)

                loss_kl = torch.tensor(0.0, device=self.device)
                if self.ref_model is not None and self.cfg.kl_coef > 0.0:
                    with torch.no_grad():
                        ref_logits, _, _, _ = self.ref_model(*obs_t)
                    log_p = F.log_softmax(logits, dim=-1)
                    log_q = F.log_softmax(ref_logits, dim=-1)
                    p = log_p.exp()
                    # Mask invalid actions (p ~ 0) safely
                    kl_per_item = torch.where(obs_t[-1], p * (log_p - log_q), torch.zeros_like(p))
                    loss_kl = (kl_per_item.sum(dim=-1) * multi_f).sum() / multi_denom

                loss = (
                    loss_pi
                    + self.cfg.value_coef * loss_v
                    + self.cfg.aux_coef * loss_aux
                    - self.cfg.entropy_coef * ent
                    + self.cfg.kl_coef * loss_kl
                )

                # Optional Offline-to-Online Expert / Human Kifu auxiliary supervised anchor
                if expert_transitions and expert_coef > 0.0:
                    eb_size = min(64, len(expert_transitions))
                    e_idxs = rng.integers(0, len(expert_transitions), size=eb_size)
                    e_batch = [expert_transitions[int(ei)] for ei in e_idxs]
                    e_obs_t = _stack_obs([b.obs for b in e_batch], self.device)
                    e_acts = torch.tensor(
                        [b.action for b in e_batch], dtype=torch.long, device=self.device
                    )
                    e_logits, _, _, _ = self.model(*e_obs_t)
                    loss = loss + expert_coef * F.cross_entropy(e_logits, e_acts)

                self.optimizer.zero_grad(set_to_none=True)
                loss.backward()
                torch.nn.utils.clip_grad_norm_(self.model.parameters(), self.cfg.max_grad_norm)
                self.optimizer.step()

                tot_pi += float(loss_pi.item())
                tot_v += float(loss_v.item())
                tot_ent += float(ent.item())
                tot_kl += float(loss_kl.item())
                updates += 1

        return {
            "steps": float(n),
            "pi_loss": tot_pi / max(updates, 1),
            "v_loss": tot_v / max(updates, 1),
            "entropy": tot_ent / max(updates, 1),
            "kl": tot_kl / max(updates, 1),
        }

    def save_checkpoint(self, path: str | Path, extra: dict[str, Any] | None = None) -> Path:
        out = Path(path)
        out.parent.mkdir(parents=True, exist_ok=True)
        payload: dict[str, Any] = {
            "model_config": self.model.config.to_dict(),
            "model_state_dict": {k: v.detach().cpu() for k, v in self.model.state_dict().items()},
            "optimizer_state_dict": self.optimizer.state_dict(),
        }
        if extra:
            payload.update(extra)
        torch.save(payload, out)
        return out
