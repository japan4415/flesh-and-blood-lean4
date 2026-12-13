const actions = {
  pass: "pass", play_card: "play", attack_weapon: "attack", activate_ability: "ability",
  defend_card: "defend", defend_done: "defendDone", pitch_card: "pitch", cancel_play: "cancel",
  pick_mode: "mode", pick_hero_target: "heroTarget", pick_weapon_target: "weaponTarget",
  pick_object_target: "objectTarget", pick_variable_resources: "resources",
  hand_to_deck_pick: "handToDeck", pick_discard_card: "discard", pick_shuffle_card: "select",
  pick_hand_cost_card: "handCost", pick_graveyard_cost: "graveCost", arsenal_put: "arsenal",
  arsenal_skip: "skipArsenal", pitch_return_pick: "pitchReturn", pick_first_player: "first",
  pick_trigger_start: "triggerStart", pick_trigger: "trigger", pick_trigger_graveyard: "graveTarget",
  pick_replacement: "replacement", concede: "concede", offer_draw: "offerDraw",
  accept_draw: "acceptDraw", decline_draw: "declineDraw",
};

export function move(a) {
  let action = actions[a.kind] ?? "choose";
  if (a.kind === "pick_shuffle_card" && a.obj1 == null) action = "confirm";
  if (a.kind === "pick_graveyard_cost" && a.obj1 == null) action = "no";
  if (a.kind === "pick_may") action = a.flag_param ? "yes" : "no";
  if (a.kind === "opt_pick") action = a.flag_param ? "top" : "bottom";
  const detail = a.rel_player ? (a.rel_player === "me" ? "0" : "1") :
    String(a.num_param ?? (action === "choose" ? a.idx + 1 : ""));
  return { index: a.idx, action, object: String(a.obj1 ?? "-"), card: "-", detail };
}

export function playerBoard(raw, seat = 0) {
  const zones = {};
  for (const [name, zone] of Object.entries(raw.zones)) {
    const key = name === "combat_chain" ? "chain" :
      name.replace(/^self_/, "self.").replace(/^opp_/, "opponent.");
    zones[key] = zone;
  }
  // Optional destruction reserves mode 0 for confirmation. Required picks start at 0.
  const required = raw.progress?.requiredDestroyTargets;
  const targets = required ?? raw.progress?.destroyTargets;
  const offset = required ? 0 : 1;
  const moves = raw.actions.map(a => {
    const original = move(a);
    if (!Array.isArray(targets) || !targets.length || a.kind !== "pick_mode" ||
        !Number.isSafeInteger(a.num_param) || a.num_param < 0) return original;
    if (offset && a.num_param === 0) return { ...original, action: "confirm", detail: "" };
    const id = targets[a.num_param - offset];
    if (!Number.isSafeInteger(id) || id < 0) return original;
    return { ...original, action: "destroySelect", object: String(id), detail: "" };
  });
  const result = raw.result === "won" ? (raw.winner === seat ? "win" : "loss") : raw.result;
  return {
    ...raw, zones, result, logSide: String(seat), acting: raw.result === "ongoing" ? "0" : "-",
    active: raw.active == null ? "-" : String(raw.active ^ seat), actions: moves,
    phase: raw.phase.replace(/_p/, "P"),
    combat: raw.combat && { attack: raw.combat.attack_power, defense: raw.combat.total_defense,
      step: raw.combat.step, damage: raw.combat.damage },
  };
}
