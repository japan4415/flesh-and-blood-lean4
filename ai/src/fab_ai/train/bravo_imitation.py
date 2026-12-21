"""Controlled initialization experiment on fixed-policy Bravo demonstrations."""

import argparse
from pathlib import Path

import torch
import torch.nn.functional as F

from fab_ai.cards.catalog import CardCatalog
from fab_ai.eval.bravo_match import sha
from fab_ai.model.network import FabPolicyValueNet, ModelConfig
from fab_ai.model.release import engine_revision, verified_checkpoint


def batch(inputs, indices):
    """Omit trailing padding, retaining every referenced card slot."""
    g, ids, features, em, kinds, slots, params, am = (x[indices] for x in inputs)
    a = int(am.nonzero()[:, 1].max()) + 1
    e = max(int(em.nonzero()[:, 1].max()) + 1, int(slots[:, :a].max()))
    return (
        g,
        ids[:, :e],
        features[:, :e],
        em[:, :e],
        kinds[:, :a],
        slots[:, :a],
        params[:, :a],
        am[:, :a],
    )


def initialize(base, catalog, mode):
    model = FabPolicyValueNet(ModelConfig.from_dict(base["model_config"]), catalog.feature_matrix)
    if mode == "finetune":
        model.load_state_dict(base["model_state_dict"])
    elif mode != "scratch":
        raise ValueError("Unknown initialization")
    return model


def train(model, data, epochs, seed):
    generator = torch.Generator().manual_seed(seed)
    target = data["targets"]
    if not data["inputs"][-1].gather(1, target[:, None]).all():
        raise ValueError("Illegal teacher action")
    opt = torch.optim.AdamW(model.parameters(), lr=0.0002)
    model.train()
    for epoch in range(epochs):
        loss_sum = correct = 0
        for ix in torch.randperm(len(target), generator=generator).split(128):
            opt.zero_grad(set_to_none=True)
            logits = model(*batch(data["inputs"], ix))[0]
            loss = F.cross_entropy(logits, target[ix])
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
            opt.step()
            loss_sum += loss.item() * len(ix)
            correct += int((logits.argmax(1) == target[ix]).sum())
        print(epoch + 1, loss_sum / len(target), correct / len(target), flush=True)


def training_seeds(base, data, mode):
    seeds = set(data["seeds"].unique().tolist())
    if mode == "finetune":
        if base.get("bravo_digest", data["identity"]["decks"][0]) != data["identity"]["decks"][0]:
            raise ValueError("Base model deck mismatch")
        seeds.update(base.get("training_seeds", []))
    if any(3100000000 <= s < 3100000500 for s in seeds):
        raise ValueError("Evaluation seed in training set")
    return sorted(seeds)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("dataset", "base", "catalog", "output"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--base-sha256", required=True)
    p.add_argument("--mode", choices=("finetune", "scratch"), required=True)
    args = p.parse_args()
    torch.set_num_threads(1)
    seed = 731
    torch.manual_seed(seed)
    base = verified_checkpoint(args.base.read_bytes(), args.base_sha256)
    data = torch.load(args.dataset, map_location="cpu", weights_only=True)
    info = data["identity"]
    if base["engine"] != engine_revision() or not info["engine"].startswith(engine_revision()):
        raise ValueError("Engine mismatch")
    if info["decks"][0] != info["decks"][1]:
        raise ValueError("Mirror deck required")
    seeds = training_seeds(base, data, args.mode)
    catalog = CardCatalog.from_json_file(args.catalog)
    model = initialize(base, catalog, args.mode)
    train(model, data, 8, seed)
    ck = {
        "model_config": base["model_config"],
        "model_state_dict": model.state_dict(),
        "engine": base["engine"],
        "bravo_digest": info["decks"][0],
        "initialization": args.mode,
        "base_sha256": args.base_sha256 if args.mode == "finetune" else None,
        "dataset_sha256": sha(args.dataset),
        "training_seeds": seeds,
        "teacher": data.get("teacher", "fixed"),
        "seed": seed,
        "epochs": 8,
    }
    with args.output.open("xb") as f:
        torch.save(ck, f)
    print(sha(args.output))


if __name__ == "__main__":
    main()
