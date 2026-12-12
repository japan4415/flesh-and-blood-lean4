// Presentation only. Combat totals come from Lean, never from adding effect descriptions.
const durations = {
  link: "このチェーンリンク中", chain: "この戦闘チェーン中", turn: "このターン中",
  action: "このアクションフェーズ中", nextAction: "次のアクションフェーズ中",
  nextEnd: "次の終了フェーズ中", nextStart: "次のターン開始まで",
  nextTurnEnd: "次のターン終了まで", arena: "発生元が場にある間", permanent: "期限なし",
};
const targets = {
  arsenal: "次の該当するアーセナル攻撃", nextCard: "次の該当する攻撃カード",
  nextAttack: "次の該当する攻撃", nextWeapon: "次の武器攻撃", nextPermanent: "次のパーマネントの攻撃",
  nextDefend: "次の該当する防御", attacks: "条件を満たす攻撃", defenders: "条件を満たす防御",
  heroes: "全ヒーロー",
};
const operations = {
  goAgain: "Go again", dominate: "Dominate", overpower: "Overpower", noAbilities: "能力を失う",
  noPower: "攻撃アクションの強化不可", noDefense: "防御の強化不可", noGoAgain: "Go again 付与不可",
  noLife: "ライフ回復不可", freeze: "凍結",
};
const counters = {
  "plus-one-power": "攻撃 +1", "minus-one-power": "攻撃 −1",
  "plus-one-defense": "防御 +1", "minus-one-defense": "防御 −1",
  energy: "エネルギー", steam: "蒸気", aim: "照準",
};
const lookup = (table, key, fallback) => Object.hasOwn(table, key) ? table[key] : fallback;
const numeric = value => /^-?\d+$/.test(value) && Number.isSafeInteger(Number(value));
const signed = value => Number(value) > 0 ? "+" + value : String(value);

function describeOperation(code) {
  const [key, n] = code.split(":");
  if (!numeric(n)) return lookup(operations, key, "その他の継続効果");
  const stat = lookup({ power: "攻撃", defense: "防御", cost: "コスト" }, key);
  if (stat) return stat + " " + signed(n);
  const prefix = lookup({ basePower: "基本攻撃 ", baseDefense: "基本防御 ", multiply: "攻撃 ×", divide: "攻撃 ÷" }, key);
  return prefix ? prefix + n : "その他の継続効果";
}

export function duelDetails(board, side, name) {
  const result = { combat: [], effects: [], counters: [], badges: new Map() };
  if (!Array.isArray(board?.duelDetails)) return result;
  const person = p => p === (board.logSide ?? side) ? "自分" : "相手";
  const face = id => id && id !== "-" ? name(id) : "カード不明";
  function target(code) {
    const [kind, id] = code.split(":");
    if (kind === "card") return face(id);
    if (kind === "weapon") return face(id) + "の攻撃";
    if (kind === "player") return person(id);
    if (kind === "attacksBy") return person(id) + "の攻撃";
    if (kind === "nextBy") return person(id) + "の次の攻撃";
    return lookup(targets, kind, "条件付き対象");
  }
  for (const row of board.duelDetails) {
    if (typeof row !== "string") continue;
    const [tag, type, ...v] = row.split("\t");
    if (tag !== "b") continue;
    if (type === "attack" || type === "defend") {
      const [card, base, effective, final] = v;
      if (!numeric(final)) continue;
      const stages = [numeric(base) ? "基本 " + base : "基本値不明"];
      if (numeric(effective) && numeric(base) && effective !== base)
        stages.push("カード補正 " + signed(effective - base));
      if (numeric(effective) && effective !== final)
        stages.push("戦闘補正 " + signed(final - effective));
      result.combat.push({ title: (type === "attack" ? "攻撃" : "防御") + " · " + face(card),
        description: stages.join("　"), value: final });
    } else if (type === "source" && numeric(v[1])) {
      result.combat.push({ title: "攻撃補正 · " + face(v[0]), description: "戦闘補正の内訳", value: signed(v[1]) });
    } else if (type === "total" && v.length === 2 && v.every(numeric)) {
      result.total = { title: "防御合計", description: "リンク全体の補正 " + signed(v[0]), value: v[1] };
    } else if (type === "effect" && v.length === 7) {
      const [p, source, scope, op, duration, waiting, uses] = v;
      const span = lookup(durations, duration, "期間不明");
      const expiry = (waiting === "true" ? "適用待ち · " : "") + span +
        (numeric(uses) && Number(uses) > 1 ? " · 残り" + uses + "回" : "");
      result.effects.push({ title: describeOperation(op) + " · " + target(scope),
        description: person(p) + "の効果 · " + (source === "-" ? "発生元不明" : face(source)), expiry });
    } else if (type === "counter" && v.length === 5) {
      const [p, id, card, key, n] = v;
      if (!numeric(n) || Number(n) <= 0 || card === "-") continue;
      const label = lookup(counters, key, key);
      result.counters.push({ title: face(card), description: person(p) + " · " + label, value: "×" + n });
      const badges = result.badges.get(id) ?? [];
      badges.push(label + (n === "1" ? "" : " ×" + n));
      result.badges.set(id, badges);
    }
  }
  if (result.total) result.combat.push(result.total);
  return result;
}
