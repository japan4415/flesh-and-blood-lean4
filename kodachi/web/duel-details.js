import { language, t } from "./duel-language.js";

// Presentation only. Combat totals come from Lean, never from adding effect descriptions.
const durations = {
  link: "このチェーンリンク中", chain: "この戦闘チェーン中", turn: "このターン中",
  action: "このアクションフェーズ中", nextAction: "次のアクションフェーズ中",
  nextEnd: "次の終了フェーズ中", nextStart: "次のターン開始まで",
  nextTurnEnd: "次のターン終了まで", arena: "発生元が場にある間", permanent: "期限なし",
};
const targets = {
  group: "指定された複数の対象",
  matching: "条件を満たすカード",
  defenderPlay: "防御側の次の該当プレイ",
  heroEnd: "次のヒーロー終了フェーズ",
  faceUpArsenal: "表向きのアーセナルからの攻撃",
  arsenal: "次の該当するアーセナル攻撃", nextCard: "次の該当する攻撃カード",
  nextAttack: "次の該当する攻撃", nextWeapon: "次の武器攻撃", nextPermanent: "次のパーマネントの攻撃",
  nextDefend: "次の該当する防御", attacks: "条件を満たす攻撃", defenders: "条件を満たす防御",
  heroes: "全ヒーロー", chainAttacks: "この戦闘チェーンの攻撃",
};
const operations = {
  lockPower: "攻撃値を固定",
  noPhysicalPrevention: "物理ダメージの軽減不可",
  runeUnpreventable: "次のルーン陣のダメージは軽減不可",
  noOwnReactionPower: "自身や攻撃リアクションによる強化不可",
  noOpponentWeapons: "相手は武器で攻撃不可",
  arsenalOnly: "アーセナルからのみプレイ可",
  arsenalDefense: "アーセナルの攻撃アクションで防御可能",
  weaponAttack: "武器攻撃が可能",
  graveyardPlay: "墓地からプレイ可能",
  oneBanished: "追放領域から1回プレイ可能",
  noPhantasm: "幻影を無効化",
  extraTurn: "追加ターンを予定",
  skipUntap: "次の終了フェーズのアンタップを省略",
  goAgain: "Go again", dominate: "Dominate", overpower: "Overpower", noAbilities: "能力を失う",
  noPower: "攻撃アクションの強化不可", noDefense: "防御の強化不可", noGoAgain: "Go again 付与不可",
  halfPower: "基本攻撃を半分にする（切り上げ）", halfDefense: "基本防御を半分にする（切り上げ）",
  noDraw: "ドロー不可", noBanished: "追放領域からのプレイ不可", noDefend: "防御不可",
  noReaction: "防御リアクションのプレイ不可", noUntap: "アンタップ不可", noEquipment: "装備の起動不可",
  actionAgain: "次のアクションに Go again", nonAttackAgain: "次の非攻撃アクションに Go again",
  secondAttack: "武器での2回目の攻撃が可能",
  noLife: "ライフ回復不可", freeze: "凍結",
};
const counters = {
  "plus-one-power": "攻撃 +1", "minus-one-power": "攻撃 −1",
  "plus-one-defense": "防御 +1", "minus-one-defense": "防御 −1",
  energy: "エネルギー", steam: "蒸気", aim: "照準",
};
const lookup = (table, key, fallback) => Object.hasOwn(table, key) ? t(table[key]) : fallback;
const numeric = value => /^-?\d+$/.test(value) && Number.isSafeInteger(Number(value));
const signed = value => Number(value) > 0 ? "+" + value : String(value);

function describeOperation(code) {
  const [key, n, amount] = code.split(":");
  if (!numeric(n)) return lookup(operations, key, t("その他の継続効果"));
  if (key === "scalePower" && numeric(amount) && +amount > 0) return t("基本攻撃 ×") + n + "/" + amount;
  if (key === "fewDefenders" && numeric(amount)) return language === "en"
    ? `Power ${signed(amount)} with fewer than ${n} defenders` : `防御カードが${n}枚未満なら攻撃 ${signed(amount)}`;
  if (key === "noPreventionFrom") return language === "en"
    ? `Cannot prevent damage of ${n} or more from this source` : `この発生元からの${n}点以上のダメージは軽減不可`;
  const stat = lookup({ runeCost: "ルーン陣1つごとのコスト", participantPower: "該当する戦闘参加カードの攻撃",
    power: "攻撃", defense: "防御", cost: "コスト", intellect: "知性" }, key);
  if (stat) return stat + " " + signed(n);
  const prefix = lookup({ basePower: "基本攻撃 ", baseDefense: "基本防御 ",
    baseCost: "基本コスト ", baseIntellect: "基本知性 ", actionsLeft: "残りアクション上限 ",
    multiply: "攻撃 ×", divide: "攻撃 ÷" }, key);
  return prefix ? prefix + n : t("その他の継続効果");
}

export function duelDetails(board, side, name) {
  const result = { combat: [], effects: [], counters: [], gear: new Map(), badges: new Map() };
  if (!Array.isArray(board?.duelDetails)) return result;
  const pendingBadges = [];
  const person = p => p === (board.logSide ?? side) ? t("自分") : t("相手");
  const face = id => id && id !== "-" ? name(id) : t("カード不明");
  function target(code) {
    const [kind, id] = code.split(":");
    if (kind === "card") return face(id);
    if (kind === "weapon") return face(id) + t("の攻撃");
    if (kind === "player") return person(id);
    if (kind === "playsBy") return person(id) + t("の該当プレイ");
    if (kind === "attacksBy") return person(id) + t("の攻撃");
    if (kind === "actionBy") return person(id) + t("の次のアクション");
    if (kind === "nextBy") return person(id) + t("の次の攻撃");
    return lookup(targets, kind, t("条件付き対象"));
  }
  for (const [index, row] of board.duelDetails.entries()) {
    if (typeof row !== "string") continue;
    const [tag, type, ...v] = row.split("\t");
    if (tag !== "b") continue;
    if (type === "attack" || type === "defend") {
      const [card, base, effective, final] = v;
      if (!numeric(final)) continue;
      const stages = [numeric(base) ? t("基本 ") + base : t("基本値不明")];
      if (numeric(effective) && numeric(base) && effective !== base)
        stages.push(t("カード補正 ") + signed(effective - base));
      // Context immediately follows its own card, including when two copies defend.
      const notes = [];
      let raw = final;
      for (let i = index + 1; i < board.duelDetails.length; i++) {
        const next = board.duelDetails[i];
        if (typeof next !== "string" || !next.startsWith("b\tcontext\t" + card + "\t")) break;
        const [, , , kind, key, value] = next.split("\t");
        if (kind === "floor" && type === "defend" && final === "0" && numeric(key) && Number(key) < 0)
          raw = key;
        if (kind === "counter" && Object.hasOwn(counters, key) && numeric(value) && Number(value) > 0)
          notes.push(t(counters[key]) + t(" カウンター ×") + value);
        if (kind === "effect" && key && value)
          notes.push(t("効果値 ") + describeOperation(key) + " · " + (value === "-" ? t("発生元不明") : face(value)));
      }
      if (numeric(effective) && effective !== raw)
        stages.push(t("戦闘補正 ") + signed(raw - effective));
      if (raw !== final) stages.push(t("防御の下限 ") + raw + " → 0");
      result.combat.push({ title: (type === "attack" ? t("攻撃") : t("防御")) + " · " + face(card),
        description: stages.join("　"), value: final, ...(notes.length && { notes }) });
    } else if (type === "source" && numeric(v[1])) {
      result.combat.push({ title: t("攻撃補正 · ") + face(v[0]), description: t("戦闘補正の内訳"), value: signed(v[1]) });
    } else if (type === "total" && v.length === 2 && v.every(numeric)) {
      result.total = { title: t("防御合計"), description: t("リンク全体の補正 ") + signed(v[0]), value: v[1] };
    } else if (type === "effect" && v.length === 7) {
      const [p, source, scope, op, duration, waiting, uses] = v;
      const span = lookup(durations, duration, t("期間不明"));
      const expiry = (waiting === "true" ? t("適用待ち · ") : "") + span +
        (numeric(uses) && Number(uses) > 1 ? t(" · 残り") + uses + t("回") : "");
      result.effects.push({ title: describeOperation(op) + " · " + target(scope),
        description: person(p) + t("の効果 · ") + (source === "-" ? t("発生元不明") : face(source)), expiry });
    } else if (type === "gear" && v.length === 6) {
      const [p, id, card, tapped, used, defense] = v;
      if (!/^[01]$/.test(p) || !numeric(id) || Number(id) < 0 ||
          ![tapped, used].every(flag => flag === "true" || flag === "false") ||
          (defense !== "-" && (!numeric(defense) || Number(defense) < 0))) continue;
      // Bind public facts to a visible object, never to every copy of a face.
      if (!card || card === "-" || card === "?" || !Object.entries(board.zones ?? {}).some(([zone, area]) =>
        /^(chain|(self|opponent)\.(hero|weapon|head|chest|arms|legs|permanent))$/.test(zone) &&
        area.cards?.some(item => item.id === id && item.card === card))) continue;
      const labels = [];
      if (tapped === "true") labels.push(t("タップ済み"));
      if (used === "true") labels.push(t("このターンに能力を起動済み"));
      if (defense !== "-") labels.push(t("防御 ") + defense);
      if (labels.length) result.gear.set(id, {
        title: face(card), description: person(p) + " · " + labels.join(" · "),
        tapped: tapped === "true", used: used === "true", defense: defense === "-" ? undefined : defense,
      });
    } else if (type === "counter" && v.length === 5) {
      const [p, id, card, key, n] = v;
      if (!numeric(n) || Number(n) <= 0 || card === "-") continue;
      const label = lookup(counters, key, key);
      result.counters.push({ title: face(card), description: person(p) + " · " + label, value: "×" + n });
      pendingBadges.push({ id, key, label, n });
    }
  }
  for (const { id, key, label, n } of pendingBadges) {
    // Effective defense includes these counters. Keep their breakdown in the dialog.
    if (result.gear.get(id)?.defense != null && ["minus-one-defense", "plus-one-defense"].includes(key)) continue;
    const badges = result.badges.get(id) ?? [];
    badges.push(label + (n === "1" ? "" : " ×" + n));
    result.badges.set(id, badges);
  }
  if (result.total) result.combat.push(result.total);
  return result;
}

// Only translate a private row for the matching hand object. Card IDs can repeat.
const decisions = {
  play: {
    frozen: "凍結中のカードはプレイできません。",
    announcement: "場の効果により、プレイの宣言が禁止されています。",
    arrow: "矢は弓をコントロールし、アーセナルからプレイします。",
    arsenal: "アーセナルからのみプレイできます。",
    outsideHand: "手札以外の領域からプレイする必要があります。",
    cost: "このコストのカードは効果で制限されています。",
    limit: "現在の効果でアクションが制限されています。",
    turn: "通常のアクションは自分のターンにプレイします。",
    phase: "通常のアクションはアクションフェーズにプレイします。",
    stack: "通常のアクションはスタックが空になるまで待ちます。",
    chain: "戦闘チェーンのこのステップでは通常のアクションをプレイできません。",
    points: "通常のアクションにはアクションポイントが1点必要です。",
    reaction: "リアクションカードは戦闘のリアクションステップでプレイします。",
    restricted: "現在のプレイ条件を満たしていません。",
  },
  defend: {
    reaction: "防御リアクションは防御カードの選択後、リアクションステップでプレイします。",
    noDefense: "このカードには防御値がありません。",
    hand: "この攻撃は手札からの防御を禁止しています。",
    dominate: "Dominate により、手札から防御に使えるのは1枚までです。",
    overpower: "Overpower により、防御に使えるアクションカードは1枚までです。",
    restricted: "この攻撃の防御条件を満たしていません。",
  },
  pitch: {
    pitchRule: "ピッチ値がないか、カード名・コスト・色の制限を受けています。",
    payment: "今回の支払い条件ではこのカードをピッチできません。",
  },
};
export function handDecision(board, side, id) {
  if (!board || board.acting !== side || !["0", "1"].includes(side) ||
      !["-", "ongoing"].includes(board.result) || !Array.isArray(board.duelDetails) ||
      !board.zones?.["self.hand"]?.cards.some(item => item.id === id && item.card && !["?", "-"].includes(item.card))) return;
  for (const row of board.duelDetails) {
    if (typeof row !== "string") continue;
    const [tag, object, kind, reason, extra] = row.split("\t");
    if (tag !== "h" || object !== id || extra !== undefined || !Object.hasOwn(decisions, kind)) continue;
    const label = { play: t("プレイ"), defend: t("防御"), pitch: t("ピッチ") }[kind];
    if (reason === "allowed") return { label: label + t("可能"), allowed: true, message: t("この局面で選べる操作です。") };
    const message = lookup(decisions[kind], reason);
    if (message) return { label: label + t("不可"), allowed: false, message };
  }
}
