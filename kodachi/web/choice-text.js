// BrowserDuel.actionPreview sends a display string alongside each legal index.
// Interpret only known templates for that action. Never use translated text as input.
const modes = {
  "赤": "Red", "黄": "Yellow", "青": "Blue",
  "手札から追放する": "Banish from hand",
  "Frostbiteを生成する": "Create a Frostbite token",
  "追放してFrostbiteの生成を置き換える": "Banish to replace Frostbite creation",
  "裏向きにする": "Turn face down",
  "Goldを破壊して再対決": "Destroy Gold and clash again",
  "The Old Switcherooを適用": "Apply The Old Switcheroo",
  "Overturn the Resultsを適用": "Apply Overturn the Results",
  "公開したカードをデッキの下へ": "Put the revealed card on the bottom of the deck",
  "攻撃力の増加を減らす効果を先に適用": "Reduce the power bonus first",
  "攻撃力の増加を大きくする効果を先に適用": "Increase the power bonus first",
  "既存の許可でプレイする": "Play using existing permission",
  "オーラを戻さない": "Do not return an aura",
  "装備を終える": "Finish equipping",
  "ライフを支払わない": "Do not pay life",
};

const replacements = {
  "Shatterを見送る": "Skip Shatter",
  "Shatterで防御中の装備を破壊": "Destroy defending equipment with Shatter",
  "ダメージへの置換を適用": "Apply damage replacement",
  "残りの任意効果を見送る": "Skip remaining optional effects",
  "すべてのダメージを防ぐ": "Prevent all damage",
  "カウンターを取り除いて防ぐ": "Remove a counter to prevent damage",
};

const slots = { 頭: "Head", 胴: "Chest", 腕: "Arms", 脚: "Legs", 武器: "Weapon" };
const fallbackNames = {
  アライ: "an ally", 選んだカード: "the chosen card", このカード: "this card", 装備: "equipment",
  攻撃力: "power", ゴールド: "Gold", パーマネント: "permanent", ピッチの置換効果: "pitch replacement",
};

function name(value) {
  if (Object.hasOwn(fallbackNames, value)) return fallbackNames[value];
  return value.replace(/^プレイヤー (\d+)$/, "Player $1").replace(/^プレイ許可 (\d+)$/, "permission $1");
}

function creation(part) {
  const match = /^(.+)を (\d+) 個作成(?:（(\d+) 個の Crank を適用）)?$/.exec(part);
  if (!match) return;
  const [, token, count, cranked] = match;
  const label = token === "トークン" ? (count === "1" ? "token" : "tokens") : token;
  return `Create ${count} ${label}` + (cranked ? ` (Crank ${cranked})` : "");
}

function heroEffect(part) {
  if (part === "1枚引く") return "draw a card";
  if (part === "ライフを1得る") return "gain 1 life";
  if (part.endsWith(" を作る")) return "create " + part.slice(0, -4);
}

// If the engine adds a new effect, retain the complete original choice.
function sequence(text, render) {
  const parts = text.split("・").map(render);
  if (parts.every(Boolean)) return parts.join(" · ");
}

function modeText(text) {
  if (Object.hasOwn(modes, text)) return modes[text];
  const trigger = /^(.+) · (効果を選ばない|全員が .+)$/.exec(text);
  if (trigger) {
    if (trigger[2] === "効果を選ばない") return trigger[1] + " · Choose no effects";
    const effects = sequence(trigger[2].slice(4), heroEffect);
    return effects ? trigger[1] + " · All heroes — " + effects : text;
  }
  if (text.endsWith("個作成") || text.endsWith("Crank を適用）")) return sequence(text, creation) ?? text;
  return text
    .replace(/^([赤黄青])(だと思う|ではないと思う)$/, (_, color, guess) =>
      (guess === "だと思う" ? "Guess " : "Guess not ") + modes[color].toLowerCase())
    .replace(/^(.+)を墓地からプレイ可能にする$/, (_, card) => "Allow playing " + name(card) + " from graveyard")
    .replace(/^(.+)の次の Clash の公開カードにパワー\+(\d+)$/, (_, hero, power) =>
      `${name(hero)} gets +${power} power on the card revealed for the next clash`)
    .replace(/^(.+)を手札に戻す$/, "Return $1 to hand")
    .replace(/^(.+)を一番下に置く（(.+)と一緒に）$/, (_, card, other) =>
      `Put ${name(card)} and ${name(other)} on the bottom of the deck`)
    .replace(/^(.+)を(?:一番下に置く|デッキの下に置く)$/, (_, card) => `Put ${name(card)} on the bottom of the deck`)
    .replace(/^(\d+) を入力$/, "Enter $1")
    .replace(/^(.+)の \+(\d+) を先に適用$/, (_, source, power) => `Apply +${power} from ${name(source)} first`)
    .replace(/^(.+)の効果でプレイする$/, (_, source) => "Play using " + name(source))
    .replace(/^(.*)（(頭|胴|腕|脚|武器)）$/, (_, card, slot) => card + " (" + slots[slot] + ")")
    .replace(/^ライフを(\d+)点支払う$/, "Pay $1 life");
}

function replacementText(text) {
  if (Object.hasOwn(replacements, text)) return replacements[text];
  const player = /^プレイヤー (\d+)(?:（(.+)）)?の(トークン)?置換を先に適用$/.exec(text);
  if (player) {
    const [, seat, hero, token] = player;
    return `Apply ${token ? "token " : ""}replacement for player ${seat}${hero ? " (" + hero + ")" : ""} first`;
  }
  return creation(text) ?? text
    .replace(/^(.+)を先に適用$/, (_, source) => "Apply " + name(source) + " first")
    .replace(/^(.+)を破壊$/, (_, card) => "Destroy " + name(card))
    .replace(/^ダメージを (\d+) にする$/, "Set damage to $1")
    .replace(/^ダメージを (\d+) 増やす$/, "Increase damage by $1")
    .replace(/^ダメージを (\d+) 減らす$/, "Reduce damage by $1")
    .replace(/^(.+)で防ぐ$/, "Prevent damage with $1")
    .replace(/^(.+)のカウンターを取り除いて防ぐ$/, "Remove a counter from $1 to prevent damage");
}

export function choiceText(action, text, locale) {
  if (!text || typeof text !== "string") return text;
  if (locale === "ja") return action === "mode" ? japaneseMode(text) : text;
  switch (action) {
    case "mode": return modeText(text);
    case "replacement": return replacementText(text);
    case "ability": return text
      .replace(/^(.+)を捨てる$/, (_, card) => "Discard " + name(card))
      .replace(/^(.+)を破壊する$/, (_, card) => "Destroy " + name(card));
    case "confirm": return text.replace(/^宣言する値 (\d+)$/, "Declare $1");
    case "handCost":
    case "objectTarget": return text.replace(/^([12])つ目$/, "Target $1");
    case "yes": return text.replace(/^(.+) (\d+)枚を破壊$/, (_, card, count) => `Destroy ${count} × ${name(card)}`);
    default: return text;
  }
}

// Some ModeSpec labels are authored in English. Keep proper names and keywords.
const japanese = {
  "Pitch two red cards": "赤のカードを2枚ピッチする",
  "Banish your hand": "手札をすべて追放する",
  "Add Hyper Driver": "Hyper Driver を追加する",
  "Add Hyper Driver on the stack": "スタック上の Hyper Driver を追加する",
  "Add Hyper Driver token": "Hyper Driver トークンを追加する",
  "Hyper Driver token": "Hyper Driver トークン",
  "Skip transformation": "変身しない",
  "Keep the materials": "素材を残す",
  "Attack again": "もう一度攻撃する",
  "Attack twice": "2回攻撃する",
  "Cost less": "コストを減らす",
  "Destroy a Frostbite": "Frostbite を1つ破壊する",
  "Destroy an Ice affliction": "氷の苦難を1つ破壊する",
  "Draw on hit": "ヒット時にカードを引く",
  "Go Again on hit": "ヒット時に Go again",
  "Go Again": "Go again",
  "Draw": "ドロー", "Life": "ライフ", "Power": "攻撃力",
  "Red": "赤", "Yellow": "黄", "Blue": "青",
  "Power for wagers": "賭けの数だけ攻撃力を増やす",
  "Pitch the top card": "デッキの一番上をピッチする",
  "Return a controlled aura": "自分のオーラを手札に戻す",
  "Unfreeze a frozen card": "カードの凍結を解除する",
  "Choose no modes": "モードを選ばない",
  "Choose all three modes": "3つのモードをすべて選ぶ",
  "Equip a Proto": "Proto を装備する",
  "Evos +1 defense": "Evo の防御 +1",
  "Put Fabricate under an Evo": "Fabricate を Evo の下に置く",
  "May banish an Evo to draw": "Evo を追放してカードを引いてもよい",
  "Give a dagger attack +2": "短剣の攻撃に +2",
  "Allow another attack with a dagger": "短剣で追加攻撃を許可する",
  "Mark on a dagger's next hit": "短剣の次のヒット時にマークする",
  "Give +2 and allow another attack": "+2 と追加攻撃の許可",
  "Give +2 and mark on the next hit": "+2 と次のヒット時のマーク",
  "Allow another attack and mark on the next hit": "追加攻撃の許可と次のヒット時のマーク",
  "Create a Gate": "Gate を生成する",
  "+2 power": "攻撃力 +2",
  "Create a Gate and +2 power": "Gate を生成し、攻撃力 +2",
  "Create a Gate and go again": "Gate を生成し、Go again",
  "+2 power and go again": "攻撃力 +2 と Go again",
  "Create a Gate, +2 power, and go again": "Gate を生成し、攻撃力 +2 と Go again",
  "Cheer": "声援を送る",
  "The crowd cheers": "観客が声援を送る",
  "The crowd boos": "観客がブーイングする",
  "Strengthen a defending action card and cheer": "防御中のアクションカードを強化し、声援を送る",
  "Threaten damage at six attack power": "攻撃力6でダメージを狙う",
  "Silence a hero unless they discard": "カードを捨てないヒーローを沈黙させる",
  "+1 Power": "攻撃力 +1",
  "Prevent defense gains": "防御の強化を防ぐ",
  "Unpreventable damage": "軽減できないダメージ",
};

function japaneseMode(text) {
  const separator = text.includes(" / ") ? " / " : " · ";
  const parts = text.split(separator).map(part => {
    if (Object.hasOwn(japanese, part)) return japanese[part];
    if (part === "Go again") return part;
    const label = part
      .replace(/^Equip with (\d+) Hyper Drivers$/, "Hyper Driver を$1枚使って装備する")
      .replace(/^Destroy frozen (.+)$/, "凍結した $1 を破壊する")
      .replace(/^Wager (Agility|Gold|Vigor)$/, "$1 を賭ける")
      .replace(/^Destroy a (Confidence|Might) or (Might|Vigor) token$/, "$1 か $2 のトークンを破壊する")
      .replace(/^Steal a (Confidence|Toughness) or (Toughness|Vigor) token$/, "$1 か $2 のトークンを奪う");
    return label !== part ? label : undefined;
  });
  return parts.every(Boolean) ? parts.join(separator) : text;
}
