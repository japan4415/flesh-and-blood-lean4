"""Exercise the built practice UI offline with touch, keyboard and controlled image responses."""

from pathlib import Path
from shutil import which

from playwright.sync_api import sync_playwright

ASSETS = Path(__file__).resolve().parents[1] / "cloudflare/public"
ORIGIN = "http://localhost:4261/"


def zone(*cards):
    return {"count": len(cards), "cards": [{"id": str(i), "card": c} for i, c in cards]}


def practice_board():
    hand = ["WTR_060_R", "WTR_065_B", "WTR_069_R", "WTR_058_Y"]
    zones = {
        "self_hand": zone(*enumerate(hand, 1)),
        "combat_chain": zone((5, "WTR_040"), (6, "WTR_054_R")),
        "self_graveyard": zone((7, "WTR_042")),
        "opp_hand": {"count": 4, "cards": []},
    }
    for side in ("self", "opp"):
        for key in ("deck", "graveyard", "pitch", "banished", "arsenal", "permanent"):
            zones.setdefault(f"{side}_{key}", zone())
        zones[f"{side}_head"] = zone((8 if side == "self" else 9, "WTR_042"))
        zones[f"{side}_hero"] = zone((f"{side}H", "WTR_039"))
        zones[f"{side}_weapon"] = zone((f"{side}W", "WTR_040"))
    return {
        "phase": "action_phase", "turn": 2, "active": 0, "result": "ongoing",
        "life": 20, "opponentLife": 20, "points": 1, "resources": 0, "zones": zones,
        "combat": {"attack_power": 7, "total_defense": 0, "step": "defend", "damage": 0},
        "duelLog": ["l\t1\t1\t0\tattack\tWTR_040\t0"],
        "duelDetails": [
            "b\tattack\tWTR_040\t5\t7\t7",
            "b\tgear\t0\t8\tWTR_042\tfalse\tfalse\t0",
            "b\tcounter\t0\t8\tWTR_042\tminus-one-defense\t1",
            "b\tgear\t1\t9\tWTR_042\tfalse\tfalse\t1",
        ],
        "actions": [{"idx": 0, "kind": "pass"}, {"idx": 1, "kind": "play_card", "obj1": 1}],
    }


def serve(route):
    url = route.request.url
    if not url.startswith(ORIGIN):
        return route.abort()
    path = url.removeprefix(ORIGIN).split("?")[0]
    if path == "api/practice":
        body = route.request.post_data_json
        if body["op"] == "session":
            return route.fulfill(json={})
        assert body["op"] in ("start", "move", "state")
        return route.fulfill(json={
            "game": body["game"], "revision": body.get("revision", 0) + 1, "board": practice_board(),
        })
    asset = ASSETS / {"": "index.html", "silver-age": "silver-age.html", "classic-constructed": "classic-constructed.html"}.get(path, path)
    if not asset.resolve().is_relative_to(ASSETS) or not asset.is_file():
        return route.abort()
    return route.fulfill(path=asset)


def check_layout(page):
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    assert page.evaluate("""() => {
        const rect = selector => document.querySelector(selector).getBoundingClientRect();
        const board = rect('#duel-board');
        const hand = rect('#duel-hand');
        const controls = rect('#duel-controls');
        return board.height > 0 && hand.bottom <= innerHeight + 1 &&
          hand.bottom <= controls.top + 1 &&
          (board.right <= hand.left + 1 || board.bottom <= hand.top + 1);
    }""")
    small = page.locator("#duel :is(button, summary, label):visible").evaluate_all("""nodes =>
        nodes.filter(node => {
          const box = node.getBoundingClientRect();
          return box.width < 44 || box.height < 44;
        }).map(node => node.outerHTML.slice(0, 120))""")
    assert not small, small


def check_keyboard(browser):
    for width, height in [(390, 844), (844, 390), (1366, 768), (1920, 1080)]:
        page = browser.new_page(viewport={"width": width, "height": height})
        page.set_default_timeout(5000)
        page.route("**/*", serve)
        page.goto(ORIGIN + "silver-age?practice")
        page.add_style_tag(content=":root {font-size: 200%}")
        press = page.keyboard.press
        for _ in range(40):
            if page.locator("#practice-start:focus").count():
                break
            press("Tab")
        assert page.locator("#practice-start:focus").count()
        press("Enter")
        page.wait_for_selector("#duel-status:focus")
        page.emulate_media(reduced_motion="reduce", forced_colors="active")
        page.wait_for_function("!document.querySelector('.duel-log input').checked")
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")

        def focused(selector):
            assert page.locator(selector + ":focus-visible").evaluate("""element => {
                const r = element.getBoundingClientRect();
                return element.contains(document.elementFromPoint(r.x + r.width/2, r.y + r.height/2));
            }""")

        press("Tab")
        focused(".duel-jumps button:first-child")
        press("Enter")
        card = "#duel-hand [data-action=selectCard]"
        focused(card)
        press("Enter")
        focused(".duel-selection [data-action=play]")
        press("Tab")
        focused(".duel-selection [data-action=inspect]")
        press("Enter")
        page.wait_for_selector("#duel-inspect[open]")
        press("Escape")
        page.wait_for_selector("#duel-inspect", state="hidden")
        focused(".duel-selection [data-action=inspect]")
        press("Escape")
        focused(card)
        press("Enter")
        with page.expect_request(lambda r: r.url == ORIGIN + "api/practice") as move:
            press("Enter")
        assert move.value.post_data_json["action"] == 1
        page.wait_for_selector("#duel-controls [data-action=pass]:enabled")
        focused("#duel-status")
        press("Tab")
        press("Tab")
        press("Enter")
        focused("#duel-controls [data-action=pass]")
        page.close()
        print(f"{width}x{height} keyboard passed")


def check_language(browser):
    page = browser.new_page(has_touch=True, is_mobile=True)
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    page.goto(ORIGIN + "silver-age?practice")
    page.tap("#practice-start")
    page.wait_for_selector("#duel")
    toggle = page.locator(".duel-language")
    card = page.locator("#duel-hand [data-action=selectCard]")
    play = page.locator(".duel-selection [data-action=play]")
    for width, height in [(390, 844), (844, 390), (1366, 768), (1920, 1080)]:
        page.set_viewport_size({"width": width, "height": height})
        card.tap()
        toggle.tap()
        assert page.locator("#duel").get_attribute("lang") == "en"
        assert play.inner_text() == "Play"
        assert card.get_attribute("aria-pressed") == "true"
        assert "Pitch" in card.get_attribute("aria-label")
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        page.keyboard.press("Escape")
        assert card.get_attribute("aria-pressed") == "false"
        assert card.evaluate("e => document.activeElement === e")
        page.tap(".duel-details-open")
        details = page.locator(".duel-details").inner_text()
        assert "Combat breakdown" in details and "Hero and equipment" in details
        assert "Defense −1" in details
        assert page.inner_text('[data-zone="self.head"] .duel-condition') == "Defense 0"
        assert page.inner_text('[data-zone="opponent.head"] .duel-condition') == "Defense 1"
        page.keyboard.press("Escape")
        card.tap()
        toggle.tap()
        assert play.inner_text() == "プレイ"
        page.tap("[data-action=deselect]")
        print(f"{width}x{height} language passed")
    toggle.tap()
    page.reload()
    page.wait_for_selector('#duel[lang="en"]')
    with page.expect_request(lambda r: r.url == ORIGIN + "api/practice") as move:
        card.tap()
        play.tap()
    assert move.value.post_data_json["action"] == 1
    page.close()


def check_settings(browser):
    moves = []
    def pass_only(route):
        body = route.request.post_data_json
        if body["op"] == "session":
            return serve(route)
        if body["op"] == "move":
            moves.append(body)
        board = practice_board()
        board["actions"] = board["actions"][:1]
        route.fulfill(json={"game": body["game"], "revision": len(moves) + 1, "board": board})

    page = browser.new_page(viewport={"width": 1366, "height": 768})
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    page.route("**/api/practice", pass_only)
    page.goto(ORIGIN + "silver-age?practice")
    page.click("#practice-start")
    page.click(".duel-language")
    page.uncheck(".duel-log input")
    page.click(".duel-settings-open")
    scale = page.locator(".duel-settings select")
    sound = page.locator(".duel-sound input")
    volume = page.locator(".duel-settings input[type=range]")
    scale.select_option("125")
    volume.fill("20")
    sound.check()
    page.keyboard.press("Escape")
    auto = page.locator(".duel-pass-settings input").first
    hold = page.locator(".duel-pass-settings input").last
    hold.uncheck()
    auto.check()
    scheduled = ".duel-pass-settings[data-scheduled]"
    page.wait_for_selector(scheduled)
    page.click(".duel-settings-open")
    assert not page.locator(scheduled).count()
    page.reload()
    page.wait_for_selector("#duel")
    assert auto.is_checked() and not hold.is_checked()
    assert not page.is_checked(".duel-log input")
    assert "after first move" in page.inner_text(".duel-pass-settings")
    assert not page.locator(scheduled).count() and not moves
    page.click('#duel-controls [data-action=pass]')
    page.wait_for_selector(scheduled)
    page.click(".duel-settings-open")
    assert scale.input_value() == "125" and sound.is_checked() and volume.input_value() == "20"
    for width, height in [(390, 844), (844, 390), (1366, 768), (1920, 1080)]:
        page.set_viewport_size({"width": width, "height": height})
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        assert page.locator(".duel-settings").evaluate("e => e.scrollWidth <= e.clientWidth")
    page.get_by_role("button", name="Reset to defaults").click()
    assert scale.input_value() == "100" and not sound.is_checked() and volume.input_value() == "50"
    page.reload()
    page.wait_for_selector("#duel")
    assert not auto.is_checked() and hold.is_checked() and page.is_checked(".duel-log input")
    assert page.locator("#duel").get_attribute("lang") == "en" and len(moves) == 1
    page.close()
    print("Settings, manual first move and pass cancellation passed")


def check_practice_recovery(browser):
    page = browser.new_page()
    page.set_default_timeout(8000)
    calls = []

    def unavailable(route):
        body = route.request.post_data_json
        calls.append(body)
        if body["op"] == "move" or (body["op"] == "start" and len(calls) <= 3):
            return route.fulfill(status=503, json={"error": "request_failed"})
        return serve(route)

    page.route("**/*", serve)
    page.route(ORIGIN + "api/practice", unavailable)
    page.goto(ORIGIN + "silver-age?practice")
    page.click("#practice-start")
    page.wait_for_function("document.querySelector('#practice-status').textContent.includes('起動できません')")
    assert calls[1] == calls[2] and calls[1]["op"] == "start"
    assert page.is_visible("#practice-start") and not page.is_visible("#practice-resume")
    assert not page.evaluate("sessionStorage.getItem('kodachi-practice-v1')")
    page.click("#practice-start")
    page.click("#duel-hand [data-action=selectCard]")
    page.click(".duel-selection [data-action=play]")
    page.click("#practice-resume")
    page.wait_for_selector("#duel")
    assert [c["op"] for c in calls[-3:]] == ["start", "move", "state"]
    assert calls[-2]["game"] == calls[-1]["game"]
    page.close()


def check_practice_arsenal(browser):
    def arsenal(route):
        body = route.request.post_data_json
        if body["op"] == "session":
            return serve(route)
        board = practice_board()
        board["zones"]["self_arsenal"] = {
            "count": 1, "cards": [{"id": "123", "card": "WTR_054_R", "faceDown": True}],
        }
        board["zones"]["opp_arsenal"] = {"count": 1, "cards": []}
        route.fulfill(json={"game": body["game"], "revision": 1, "board": board})

    page = browser.new_page(viewport={"width": 390, "height": 844}, has_touch=True)
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    page.route("**/api/practice", arsenal)
    page.goto(ORIGIN + "silver-age?practice")
    page.tap("#practice-start")
    own = page.locator('[data-zone="self.arsenal"]')
    own.locator(".duel-card-name").wait_for()
    assert own.locator(".duel-condition").inner_text() == "裏向き"
    opponent = page.locator('[data-zone="opponent.arsenal"]')
    assert opponent.is_visible() and not opponent.locator(".duel-card-name").count()
    own.locator("button[data-action=inspect]").tap()
    page.wait_for_selector("#duel-inspect[open]")
    assert own.locator(".duel-card-name").inner_text() in page.inner_text("#duel-inspect-title")
    page.close()


def check_practice_import(browser):
    cards = [f'WTR_{i}_{"RYB"[(i-176)%3]}' for i in range(176, 196)]
    pool = " ".join(["WTR_114", "WTR_115", *cards, *cards])
    for saved in (False, True):
        page = browser.new_page(viewport={"width": 390, "height": 844}, has_touch=True)
        page.set_default_timeout(8000)
        page.route("**/*", serve)
        page.goto(ORIGIN)
        page.evaluate("""deck => localStorage.setItem("kodachi-decks-v1/silver-age",
            JSON.stringify([{ name: "Test", deck }]))""", pool)
        page.goto(ORIGIN + "silver-age?practice")
        page.select_option("#practice-deck", pool if saved else "import")
        if not saved:
            page.fill("#practice-input", "Hero: WTR_114\nWTR_115\n" + "\n".join(cards * 2))
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        sent = []
        page.on("request", lambda r: sent.append(r.post_data_json) if r.url.endswith("/api/practice") else None)
        page.tap("#practice-start")
        page.wait_for_selector("#duel")
        assert [r["pool"] for r in sent if r["op"] == "start"] == [pool]
        assert not page.is_visible("#practice-deck")
        page.close()


def check_page_language(browser):
    page = browser.new_page(viewport={"width": 390, "height": 844})
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    requests = []
    page.on("request", lambda req: requests.append(req.url))
    page.goto(ORIGIN)
    page.click("#page-language")
    assert page.inner_text("h1") == "Play online"
    assert not any("/wasm/" in url or "/api/" in url for url in requests)
    page.evaluate("""localStorage.setItem("kodachi-decks-v1/silver-age",
        JSON.stringify([{name: "勝利", deck: "WTR_039 WTR_040"}]))""")
    page.click('a[href="/silver-age"]')
    page.wait_for_selector('#deck-saved option[value="勝利"]', state="attached")
    assert "Young hero" in page.inner_text("#deck-rules")
    page.click("#deck-check")
    page.wait_for_selector('#constructed-feedback[data-error]')
    assert "Enter a Fabrary" in page.inner_text("#constructed-feedback")
    page.click("#page-language")
    assert "Fabrary の" in page.inner_text("#constructed-feedback")
    page.fill("#constructed-deck", "Hero: Bravo\n勝利")
    page.click("#page-language")
    assert page.input_value("#constructed-deck") == "Hero: Bravo\n勝利"
    assert page.text_content('#deck-saved option[value="勝利"]') == "勝利"
    page.click("#practice-link")
    page.select_option("#practice-opponent", "sample")
    page.click("#page-language")
    assert page.input_value("#practice-opponent") == "sample"
    page.click("#practice-start")
    page.wait_for_selector("#duel")
    page.click(".duel-language")
    assert page.get_attribute("html", "lang") == "en"
    assert page.text_content("#practice-status") == "Your turn."
    page.close()
    print("Home, deck, practice and duel language passed")


def check_required_destruction(browser):
    page = browser.new_page(viewport={"width": 390, "height": 844}, has_touch=True)
    page.set_default_timeout(5000)
    moves = []

    def destroy(route):
        body = route.request.post_data_json
        if body["op"] == "session":
            return serve(route)
        if body["op"] == "move":
            moves.append(body["action"])
        board = practice_board()
        board["zones"]["opp_permanent"] = zone((2, "TCC_107"), (1, "TCC_105"), (0, "TCC_105"))
        board["progress"] = {"kind": "selection", "count": 1, "limit": 2,
                             "automatic": True, "requiredDestroyTargets": [2]}
        board["actions"] = [{"idx": 0, "kind": "pick_mode", "num_param": 0}]
        route.fulfill(json={"game": body["game"], "revision": len(moves) + 1, "board": board})

    page.route("**/*", serve)
    page.route("**/api/practice", destroy)
    page.goto(ORIGIN + "silver-age?practice")
    page.tap("#practice-start")
    assert "1 / 2" in page.inner_text(".duel-progress")
    assert not page.locator("#duel-controls [data-action=confirm]").count()
    page.tap('[data-zone="opponent.permanent"] [data-object="2"]')
    page.tap(".duel-selection [data-action=destroySelect]")
    page.wait_for_selector('[data-object="2"]:enabled[aria-pressed=false]')
    assert moves == [0]
    page.close()
    print("Required destruction preserves mode zero passed")


def check_wasm_choices(browser):
    page = browser.new_page(viewport={"width": 390, "height": 844})
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    # Feed a synthetic BrowserDuel frame directly to the shared UI without a peer.
    page.route("**/constructed-entry.js", lambda route: route.fulfill(
        content_type="text/javascript", body=r"""
        import { createDuelBoard, decodeDuel } from "./duel.js";
        for (const node of document.querySelectorAll(".draft-heading,#room,#constructed-lobby")) node.hidden = true;
        const view = createDuelBoard(({index}) => window.played = index, {standalone: true});
        view.show(decodeDuel({seat: 1, side: "0", revision: 1, heroes: [], board: [
          "v\tactionPhase\t1\t0\t0\t20\t20\t0\t1\t0\t-",
          "z\tself.hand\t1\t5:A",
          "a\t3\tplay\t5\tA",
          "a\t6\tplay-right\t5\tA",
          "a\t7\tmeld\t5\tA",
          "a\t9\tmode\t-\t-\t攻撃力の増加を減らす効果を先に適用",
        ].join("\n")}), false, false);
        """))
    page.goto(ORIGIN + "silver-age")
    page.click(".duel-language")
    assert "Reduce the power bonus first" in page.inner_text('[data-index="9"]')
    page.click("#duel-hand [data-action=selectCard]")
    assert page.locator(".duel-selection [data-index]").all_text_contents() == [
        "Play left half", "Play right half", "Play both halves (Meld)",
    ]
    page.click(".duel-language")
    assert page.inner_text('[data-index="7"]') == "両側をプレイ（Meld）"
    page.click('[data-index="7"]')
    assert page.evaluate("window.played") == 7
    page.close()
    print("WASM choice language and Meld passed")


def selection_latency(page):
    page.evaluate("""() => {
      window.responseMs = undefined;
      document.addEventListener("click", event => {
        const start = event.timeStamp;
        requestAnimationFrame(() => requestAnimationFrame(() => {
          if (document.querySelector(".duel-selection [data-action=play]")) {
            window.responseMs = performance.now() - start;
          }
        }));
      }, {once: true, capture: true});
    }""")
    page.click("#duel-hand [data-action=selectCard]")
    page.wait_for_function("window.responseMs !== undefined")
    return page.evaluate("responseMs")


def check_images(browser):
    page = browser.new_page(viewport={"width": 390, "height": 844})
    page.set_default_timeout(5000)
    svg = '<svg xmlns="http://www.w3.org/2000/svg" width="63" height="88"/>'
    images = []
    pending = []
    delay = True
    fail = False

    def respond(route):
        request = route.request
        if request.resource_type == "image":
            images.append(request.url)
            if delay:
                pending.append(route)
                return
            if fail:
                return route.abort()
            return route.fulfill(content_type="image/svg+xml", body=svg)
        return serve(route)

    page.route("**/*", respond)
    # Use the real frame decoder with a private hand, duplicate faces and changing actions.
    page.route("**/constructed-entry.js", lambda route: route.fulfill(
        content_type="text/javascript", body=r"""
        import { createDuelBoard, decodeDuel } from "./duel.js";
        for (const node of document.querySelectorAll(".draft-heading,#room,#constructed-lobby")) node.hidden = true;
        const view = createDuelBoard(({index}) => window.played = index, {standalone: true});
        const card = id => ({ name: id, number: id, image: "/art/" + id });
        view.setCatalog({ A: card("A"), B: card("B"), SECRET: card("SECRET") });
        window.showFrame = (revision, hand, index) => view.show(decodeDuel({
          seat: 1, side: "0", revision, heroes: [], board: [
            "v\tactionPhase\t1\t0\t0\t20\t20\t0\t1\t0\t-",
            "z\topponent.hand\t1\t4:SECRET",
            "z\tself.hand\t2\t" + hand,
            "a\t" + index + "\tplay\t5\tA",
          ].join("\n")
        }), false, false);
        showFrame(1, "5:A 6:A", 1);
        """))
    page.goto(ORIGIN + "silver-age", wait_until="domcontentloaded")
    page.wait_for_selector("#duel-hand button")
    for width, height in [(1920, 1080), (1366, 768), (844, 390), (390, 844)]:
        page.set_viewport_size({"width": width, "height": height})
        samples = []
        for _ in range(5):
            samples.append(selection_latency(page))
            page.click("[data-action=deselect]")
        print(f"{width}x{height} images pending, two frames, 5 clicks "
              f"median {sorted(samples)[2]:.1f} ms, max {max(samples):.1f} ms")
    page.click("#duel-hand [data-action=selectCard]")
    assert pending
    target = page.locator(".duel-selection [data-action=play]")
    initial = target.bounding_box()
    delay = False
    for route in pending:
        route.fulfill(content_type="image/svg+xml", body=svg)
    page.wait_for_function("""() => {
      const nodes = [...document.querySelectorAll('#duel-hand img')];
      return nodes.length === 2 && nodes.every(img => img.naturalWidth && img.fetchPriority === 'high');
    }""")
    assert target.bounding_box() == initial
    page.click("[data-action=deselect]")
    page.dispatch_event("#duel-hand [data-action=selectCard]", "pointerdown",
                        {"pointerType": "touch", "isPrimary": True})
    page.evaluate("""() => {
      const old = [...document.querySelectorAll('#duel-hand img')];
      showFrame(2, "5:A 6:A", 9);
      if (!old.every(img => img.isConnected)) throw Error("Recreated image");
    }""")
    page.wait_for_timeout(550)
    assert not page.is_visible("#duel-inspect")
    page.click("#duel-hand [data-action=selectCard]")
    page.click(".duel-selection [data-action=play]")
    assert page.evaluate("window.played") == 9
    fail = True
    page.evaluate('showFrame(3, "5:B 6:-", 10)')
    page.wait_for_function("!document.querySelector('#duel-hand img')")
    assert images.count(ORIGIN + "art/B") == 1
    page.evaluate('showFrame(4, "5:B 6:-", 11)')
    assert page.locator("#duel-hand img").count() == 0
    assert page.locator("#duel-hand .card-fallback").inner_text() == "B"
    assert images.count(ORIGIN + "art/B") == 1
    fail = False
    page.click("#duel-hand [data-action=selectCard]")
    page.click(".duel-selection [data-action=inspect]")
    page.wait_for_function("document.querySelector('#duel-inspect img')?.naturalWidth > 0")
    assert images.count(ORIGIN + "art/B") == 2
    assert ORIGIN + "art/SECRET" not in images
    assert "SECRET" not in page.inner_html("#duel")
    page.close()
    print("Image reuse, action refresh, hidden cards and retry passed")


def priority_page(browser):
    page = browser.new_page(reduced_motion="reduce")
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    page.route("**/constructed-entry.js", lambda route: route.fulfill(content_type="text/javascript", body="""
        import { createDuelBoard } from "./duel.js";
        import { playerBoard } from "./actor.js";
        for (const el of document.querySelectorAll(".draft-heading,#room,#constructed-lobby")) el.hidden = true;
        const view = createDuelBoard(() => {}, { standalone: true });
        let frame;
        window.priority = (seat, active, acting, revision) => {
          const board = playerBoard(window.fixture);
          Object.assign(board, { active, acting });
          if (acting !== seat) board.actions = [];
          frame = { seat: Number(seat) + 1, side: seat, revision, heroes: [], board };
          view.show(frame, false, false);
        };
        window.refresh = (paused, pending, playback) => view.show(frame, paused, pending, { playback });
        window.catalog = data => view.setCatalog(data);
    """))
    page.goto(ORIGIN + "silver-age")
    page.evaluate("data => window.fixture = data", practice_board())
    return page


def check_priority(browser):
    page = priority_page(browser)
    page.set_viewport_size({"width": 390, "height": 844})
    marker = page.locator(".duel-acting:visible")
    revision = 0
    for seat, other in [("0", "1"), ("1", "0")]:
        for active in [seat, other]:
            for acting in [seat, other, "-"]:
                revision += 1
                page.evaluate("args => priority(...args)", [seat, active, acting, revision])
                turn = "自分" if active == seat else "相手"
                assert f"{turn}のターン" in page.inner_text("#duel-status")
                if acting == "-":
                    assert not marker.count()
                    continue
                player = "self" if acting == seat else "opponent"
                assert marker.count() == 1 and marker.inner_text() == "操作中"
                assert page.is_visible(f'[data-player="{player}"] .duel-acting')
                for state in [[True, False, False], [False, True, False], [False, False, True]]:
                    page.evaluate("args => refresh(...args)", state)
                    assert not marker.count()
                page.evaluate("refresh(false,false,false)")
                assert marker.count() == 1
    page.evaluate("priority('1','0','1',20)")
    page.evaluate("catalog({})")
    assert marker.inner_text() == "操作中"
    page.click(".duel-language")
    assert marker.inner_text() == "Acting"
    assert page.evaluate("""() => {
      const field = document.querySelector("[data-player=self]");
      return field.querySelector(".duel-hand-count").getBoundingClientRect().top <
        field.querySelector(".duel-life").getBoundingClientRect().bottom;
    }""")
    page.close()
    print("Turn owner and priority on both seats passed")


def check_decision_history(browser):
    page = priority_page(browser)
    page.evaluate("""() => {
        fixture.duelLog = [];
        fixture.actions = [{idx:0, kind:'attack_weapon', obj1:'selfW'}];
        priority('0','0','0',1);
    }""")
    page.click('[data-zone="self.weapon"] button')
    page.click('.duel-selection [data-action="inspect"]')
    assert "攻撃" in page.inner_text(".duel-explanation")
    page.keyboard.press("Escape")
    page.click('[data-action="deselect"]')
    page.click('[data-zone="self.hero"] button')
    assert "操作対象外" in page.inner_text(".duel-explanation")
    page.keyboard.press("Escape")
    page.evaluate(r"""() => {
        fixture.duelLog = ['l\t1\t2\t1\tgearDestroyed\tWTR_042\t0'];
        priority('0','1','1',2);
    }""")
    page.click(".duel-details-open")
    assert "直近の装備" in page.inner_text(".duel-details")
    assert "破壊済み" in page.inner_text(".duel-details")
    page.evaluate("fixture.duelLog=[]; priority('0','1','1',3)")
    assert "破壊済み" not in page.inner_text(".duel-details")
    page.close()
    print("Card actions and public gear destruction history passed")


def check_swiss_rounds(browser):
    # The draft shell is intentionally absent from the Worker build.
    page = browser.new_page(viewport={"width": 1366, "height": 768})
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    page.route(ORIGIN + "draft", lambda r: r.fulfill(path=ASSETS.parents[1] / "web/draft.html"))
    page.route("**/draft.js", lambda r: r.fulfill(content_type="text/javascript", body=r"""
        import { createSwissResults, decodeSwiss, decodeSwissSeat } from "./swiss.js";
        import { createDuelBoard, decodeDuel } from "./duel.js";
        const results = createSwissResults(() => window.advanced = true);
        const board = createDuelBoard(() => {});
        window.roundView = ([round, status, me]) => {
          const seats = [1,2,3,4,5,6,7,8];
          const scored = status === "playing" ? round - 1 : round;
          const pairs = [0,1,2,3].map(i => [i+1, 5+(i+round-1)%4]);
          const event = decodeSwiss([
            "v\t" + round + "\t3\t" + status,
            ...pairs.map(pair => "p\t" + pair.join("\t") + "\t" + (status === "playing" ? "-" : "draw")),
            ...seats.map(i => "s\t" + i + "\t0\t0\t" + scored)
          ].join("\n"));
          const pair = pairs.find(pair => pair.includes(me));
          const side = pair.indexOf(me);
          const state = decodeSwissSeat(pair[1-side] + "\t" + side + "\t" + round + "\tH\nH\n" +
            "v\tactionPhase\t1\t0\t0\t20\t20\t0\t1\t0\t" + (status === "playing" ? "-" : "draw"), me, event);
          board.show(decodeDuel(state), false, false);
          results.show(event, me, false);
        };
    """))
    page.goto(ORIGIN + "draft")
    for round_no in range(1, 4):
        for seat in range(1, 9):
            page.evaluate("roundView", [round_no, "playing", seat])
            assert page.locator("#swiss-tables tr[data-mine]").count() == 1
            assert page.is_visible("#duel-board")
            final = round_no == 3
            page.evaluate("roundView", [round_no, "final" if final else "review", seat])
            assert page.locator("#swiss-standings tr").count() == 8
            assert page.inner_text("#swiss-standings tr[data-mine] th") == str(seat)
            assert page.is_visible("#swiss-next") == (not final and seat == 1)
            if not final and seat == 1:
                page.click("#swiss-next")
                assert page.evaluate("window.advanced")
                page.evaluate("window.advanced=false")
            if final:
                assert f"{seat}位" in page.inner_text("#duel-status")
    page.close()
    print("Eight Swiss seats, three rounds and final standings passed")


def check_combat_details(browser):
    page = priority_page(browser)
    page.set_viewport_size({"width": 390, "height": 844})
    page.evaluate("delete fixture.duelDetails")
    page.evaluate("priority('0','1','0',1)")
    summary = page.locator(".duel-arena-header")
    rows = page.locator(".duel-details .duel-detail-row")
    assert "ダメージ見込み 0" in summary.get_attribute("aria-label")
    summary.press("Enter")
    assert "攻撃 7 − 防御 0" in rows.first.inner_text()
    assert rows.locator("b").all_text_contents() == ["+7", "0"]
    page.keyboard.press("Escape")
    assert page.is_visible(".duel-arena-header:focus")
    page.click(".duel-language")
    page.evaluate("fixture.combat.damage = null; priority('1','0','1',2)")
    page.set_viewport_size({"width": 667, "height": 375})
    assert summary.evaluate("el => el.scrollWidth <= el.clientWidth")
    summary.click()
    assert "Damage is unknown" in rows.nth(1).inner_text()
    assert rows.locator("b").all_text_contents() == ["+7", "Unknown"]
    page.evaluate("Object.assign(fixture.combat, {step:'resolution', damage:3}); priority('1','0','1',3)")
    assert "Damage dealt" in rows.nth(1).inner_text()
    assert rows.locator("b").all_text_contents() == ["+7", "3"]
    page.evaluate("delete fixture.combat; priority('1','0','1',4)")
    assert not page.is_visible(".duel-details") and not summary.count()
    page.close()
    print("Projected, unknown and dealt damage in combat details passed")


def check_desktop(browser):
    page = browser.new_page()
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    page.goto(ORIGIN + "silver-age?practice")
    page.click("#practice-start")
    page.wait_for_selector("#duel-hand button")
    for width, height in [(1366, 768), (1920, 1080)]:
        page.set_viewport_size({"width": width, "height": height})
        assert page.evaluate("""() => {
          const root = document.documentElement;
          return root.scrollWidth <= innerWidth && root.scrollHeight <= innerHeight;
        }""")
        for selector in ["#duel-board", "#duel-hand", ".duel-log", "#duel-controls", ".duel-priority"]:
            assert page.locator(selector).evaluate("""element => {
              const r = element.getBoundingClientRect();
              return r.width && r.height && r.top >= 0 && r.bottom <= innerHeight &&
                element.contains(document.elementFromPoint(r.x + r.width/2, r.y + r.height/2));
            }"""), selector
        page.hover("#duel-hand [data-action=selectCard]")
        assert page.locator("#duel-preview").is_visible()
        assert page.inner_text("#duel-preview-title") in page.inner_text("#duel-hand")
        print(f"{width}x{height} desktop passed")
    page.close()


def check_hold(page, session):
    card = page.locator("#duel-hand [data-action=selectCard]")
    card.scroll_into_view_if_needed()
    box = card.bounding_box()
    point = {"x": box["x"] + box["width"]/2, "y": box["y"] + box["height"]/2}

    def touch(event, points):
        session.send("Input.dispatchTouchEvent", {"type": event, "touchPoints": points})

    dialog = page.locator("#duel-inspect")
    touch("touchStart", [point])
    touch("touchCancel", [])
    page.wait_for_timeout(550)
    assert not dialog.is_visible()
    for selected in ["false", "true"]:
        if selected == "true":
            card.tap()
        touch("touchStart", [point])
        dialog.wait_for(state="visible", timeout=2000)
        touch("touchEnd", [])
        assert page.inner_text("#duel-inspect-title") in card.get_attribute("aria-label")
        page.tap("#duel-inspect button")
        assert card.get_attribute("aria-pressed") == selected
    page.tap("[data-action=deselect]")


def check_deck_preview(browser):
    page = browser.new_page(viewport={"width": 320, "height": 568}, has_touch=True)
    page.set_default_timeout(5000)
    page.route("**/*", serve)
    # Even without WASM or image service, the imported pool remains inspectable.
    for path, hero in [("silver-age", "WTR_039"), ("classic-constructed", "WTR_038")]:
        page.goto(ORIGIN + path)
        deck = "\n".join([hero, "WTR_040", "WTR_060_R", "WTR_060_R", "WTR_065_B"])
        page.fill("#constructed-deck", deck)
        page.tap("#deck-check")
        page.wait_for_selector("#deck-editor:not([disabled]) #deck-result")
        assert page.inner_text("#deck-pitches [data-pitch=all] b") == "4"
        red = page.locator('#deck-pitches [data-pitch="1"]')
        assert red.locator("b").inner_text() == "2"
        red.tap()
        row = page.locator("#deck-cards li:visible button")
        assert row.count() == 1 and "×2" in row.inner_text()
        row.tap()
        page.wait_for_selector("#deck-detail[open]")
        assert "WTR060" in page.inner_text("#deck-detail-info")
        page.keyboard.press("Escape")
        assert row.evaluate("el => el === document.activeElement")
        page.click("#page-language")
        assert "Red" in red.inner_text() and red.get_attribute("aria-pressed") == "true"
        page.tap("#deck-hero")
        assert "No pitch" in page.inner_text("#deck-detail-info")
        page.tap("#deck-detail button")
        assert page.input_value("#constructed-deck") == deck
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        page.fill("#constructed-deck", "")
        assert page.is_hidden("#deck-result")
        page.click("#page-language")
    page.close()
    print("Deck pitch counts, filters and offline card details passed")


def check_replay_access(browser):
    page = browser.new_page(viewport={"width": 390, "height": 844})
    page.set_default_timeout(5000)
    sessions = []
    pending = []
    failures = {"branch": 503}

    def history(route):
        op = route.request.post_data_json["op"]
        if op == "branch" and op not in failures:
            pending.append(route)
            return
        if op in failures:
            return route.fulfill(status=failures[op], json={"error": "request_failed"})
        if op == "session":
            sessions.append(op)
            return route.fulfill(json={})
        if op == "list":
            return route.fulfill(json={"games": [{"game": "test", "uploaded": "2026-01-01"}]})
        assert op == "replay"
        recorded = practice_board()
        recorded["zones"]["self_hand"] = zone((1, "WTR_060_R"), (2, "WTR_060_R"))
        recorded["actions"].append({"idx": 2, "kind": "play_card", "obj1": 2})
        return route.fulfill(json={
            "model": "test-model", "compatible": True,
            "frames": [{"board": recorded, "action": 2, "review": {"value": .4, "policy": [.1, .3, .6]}}],
            "final": {**practice_board(), "result": "draw"},
        })

    page.route("**/*", serve)
    page.route(ORIGIN + "api/practice", history)
    page.goto(ORIGIN + "silver-age?practice&history")
    page.click("#games button")
    page.wait_for_selector("#review-focus:enabled")
    for width, height in [(1366, 768), (1920, 1080)]:
        page.set_viewport_size({"width": width, "height": height})
        assert page.evaluate("""() => {
          const rect = selector => document.querySelector(selector).getBoundingClientRect();
          return rect("#duel-hand").bottom <= innerHeight && rect("#comparison").left >= rect("#duel").right &&
            document.documentElement.scrollWidth <= innerWidth;
        }""")
        assert page.is_visible("#duel-preview") and page.is_visible(".duel-log")
    assert page.locator("#duel-hand [data-played]").count() == 1
    assert page.locator("#duel-hand .duel-card").nth(1).get_attribute("data-played") == "実際の手"
    assert page.input_value("#alternative") == "0"
    page.press("#comparison button[data-choice='1']", "Enter")
    assert page.is_visible("#try-move:focus") and page.input_value("#alternative") == "1"
    assert page.is_visible("#comparison [data-choice='1'][aria-pressed=true]")
    page.set_viewport_size({"width": 390, "height": 844})
    page.focus("#review-focus")
    page.keyboard.press("Enter")
    assert page.is_visible("#review-focus:focus") and not page.is_visible("#evaluation")
    for label in ["Details", "詳細へ"]:
        page.click(".duel-language")
        assert page.inner_text("#review-focus") == label
        for width, height in [(320, 568), (844, 390), (390, 844)]:
            page.set_viewport_size({"width": width, "height": height})
            assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
            for selector in ["#prev", "#jump", "#next", "#review-focus", "#duel-board", "#duel-hand"]:
                box = page.locator(selector).bounding_box()
                assert box and min(box["width"], box["height"]) >= 44, (selector, box)
                assert box["y"] >= 0 and round(box["y"] + box["height"]) <= height, (selector, box)
    page.press("#next", "Enter")
    assert page.is_visible("#jump:focus") and page.input_value("#jump") == "1"
    assert not page.locator("#duel-hand [data-played]").count()
    page.press("#review-focus", "Space")
    assert page.inner_text("#played") == "終局" and not page.is_visible("#branch")
    page.press("#prev", "Enter")
    assert page.is_visible("#jump:focus")
    page.click("#try-move")
    page.wait_for_function("document.querySelector('#branch-note').textContent.includes('引き続き')")
    assert page.is_visible("#duel") and "60.0%" in page.inner_text("#comparison")

    def cleared():
        page.wait_for_selector("#history > summary:focus")
        assert not page.is_visible("#duel") and not page.is_visible("#playback")
        assert not page.locator("#games button, #comparison div, #duel-hand img, #duel-board img, #alternative option").count()
        assert "test-model" not in page.text_content("#history")
        assert "Cookie" in page.inner_text("#practice-status")

    del failures["branch"]
    with page.expect_request(lambda r: r.url == ORIGIN + "api/practice"):
        page.click("#try-move")
    assert page.is_disabled("#review-focus")
    page.click("#return-frame")
    assert page.is_enabled("#review-focus")
    pending.pop().fulfill(status=401, json={"error": "request_failed"})
    cleared()
    failures["replay"] = 404
    page.click("#history > summary")
    page.click("#games button")
    cleared()
    failures["list"] = 403
    page.click("#history > summary")
    page.wait_for_function("!document.querySelector('#history').open")
    cleared()
    failures.clear()
    page.click("#history > summary")
    page.click("#games button")
    page.wait_for_selector("#duel")
    assert len(sessions) == 4
    assert "60.0%" in page.inner_text("#comparison")
    page.close()
    print("Replay access loss, transient failure and session recovery passed")


def check_match_invitation(browser):
    page = browser.new_page(viewport={"width": 320, "height": 568})
    page.set_default_timeout(6000)
    page.route("**/*", serve)
    page.add_init_script("""Object.defineProperty(navigator, "clipboard", { value: {
      writeText: async text => {
        if (window.denyCopy) throw new Error();
        window.copied = text;
      }
    } });""")
    calls = []
    joined = False
    finished = False
    expired = False
    token = "test-invite"

    def match(route):
        body = route.request.post_data_json
        calls.append(body)
        op = body["op"]
        if op == "session":
            return route.fulfill(json={})
        game = body["game"]
        if op == "join":
            if expired:
                return route.fulfill(status=410, json={"error": "request_failed"})
            return route.fulfill(json={"game": game, "seat": 1, "result": "ongoing", "board": None})
        if finished:
            return route.fulfill(json={"game": game, "seat": 0, "result": "won", "winner": 0})
        if joined:
            seat = int(any(call["op"] == "join" for call in calls))
            return route.fulfill(json={"game": game, "seat": seat, "result": "ongoing",
                                       "revision": 0, "board": practice_board()})
        return route.fulfill(json={"game": game, "seat": 0, "invite": token})

    page.route(ORIGIN + "api/match", match)
    page.goto(ORIGIN + "silver-age?match&extra=private")
    if not page.locator('meta[name="fab-matches"]').count():
        page.close()
        return
    page.click("#match-start")
    page.wait_for_selector("#match-url")
    link = page.input_value("#match-url")
    game = next(call["game"] for call in calls if call["op"] == "create")
    assert link == ORIGIN + "silver-age?match=" + game + "#" + token
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    page.click("#match-copy")
    assert page.evaluate("window.copied") == link
    page.evaluate("window.denyCopy = true")
    page.click("#match-copy")
    page.wait_for_selector("#match-url:focus")
    assert page.locator("#match-url").evaluate("el => el.selectionEnd - el.selectionStart") == len(link)
    joined = True
    page.wait_for_selector("#duel")
    assert not page.input_value("#match-url") and not page.text_content("#match-copy-result")
    finished = True
    page.reload()
    page.wait_for_selector("#match-start")
    assert "再戦" in page.inner_text("#match-start")
    assert "相手が参加" in page.inner_text("#match-help")
    assert sum(call["op"] == "create" for call in calls) == 1
    finished = joined = False
    page.click("#match-start")
    page.wait_for_selector("#match-url")
    assert game not in page.input_value("#match-url")
    assert "再戦" not in page.inner_text("#match-help")
    joined = True

    page.close()
    page = browser.new_page()
    page.set_default_timeout(6000)
    page.route("**/*", serve)
    page.route(ORIGIN + "api/match", match)
    calls.clear()
    page.goto(link)
    page.wait_for_selector("#match-join")
    assert not calls
    page.click("#match-join")
    page.wait_for_function("!location.hash")
    assert calls[-1] == {"op": "join", "game": game, "invite": token}
    page.reload()
    page.wait_for_selector("#duel")
    assert calls[-1]["op"] == "state" and "invite" not in calls[-1]
    expired = True
    page.goto(ORIGIN + "silver-age?match")
    page.goto(link)
    page.click("#match-join")
    page.wait_for_selector("#match-start")
    assert page.is_hidden("#match-retry")
    assert "新しいリンク" in page.inner_text("#match-status")
    page.click("#page-language")
    assert "new link" in page.inner_text("#match-status")
    page.close()
    print("Server match invitation, copy fallback, seat recovery and expiry passed")


def main():
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=which("chromium"))
        page = browser.new_page(has_touch=True, is_mobile=True)
        page.set_default_timeout(8000)
        page.route("**/*", serve)
        page.goto(ORIGIN + "silver-age?practice")
        page.tap("#practice-start")
        page.wait_for_selector("#duel")
        session = page.context.new_cdp_session(page)
        for width, height in [(390, 844), (844, 390), (320, 568), (667, 375)]:
            page.set_viewport_size({"width": width, "height": height})
            page.evaluate("scrollTo(0, 0)")
            check_hold(page, session)
            check_layout(page)
            page.tap("#duel-hand [data-action=selectCard]")
            check_layout(page)
            page.tap(".duel-selection [data-action=inspect]")
            page.tap("#duel-inspect button")
            page.tap("[data-action=deselect]")
            page.tap(".duel-log-open")
            page.tap(".duel-log-drawer > button")
            page.tap(".duel-details-open")
            page.tap(".duel-details header button")
            page.tap(".duel-arena-header")
            page.tap(".duel-details header button")
            with page.expect_request(lambda r: r.url == ORIGIN + "api/practice") as move:
                page.tap("#duel-hand [data-action=selectCard]")
                page.tap(".duel-selection [data-action=play]")
            assert move.value.post_data_json["action"] == 1
            page.wait_for_selector("#duel-controls [data-action=pass]:enabled")
            print(f"{width}x{height} passed")
        page.close()
        check_deck_preview(browser)
        check_match_invitation(browser)
        check_replay_access(browser)
        check_decision_history(browser)
        check_swiss_rounds(browser)
        check_combat_details(browser)
        check_priority(browser)
        check_desktop(browser)
        check_keyboard(browser)
        check_language(browser)
        check_settings(browser)
        check_practice_recovery(browser)
        check_practice_arsenal(browser)
        check_practice_import(browser)
        check_page_language(browser)
        check_required_destruction(browser)
        check_wasm_choices(browser)
        check_images(browser)
        browser.close()


if __name__ == "__main__":
    main()
