"""Teacher agreement on held-out decisions before the practice payment filter."""

import argparse
import json
from collections import Counter
from pathlib import Path

import torch

from fab_ai.cards.catalog import CardCatalog
from fab_ai.model.release import verified_checkpoint
from fab_ai.train.bravo_imitation import initialize


@torch.inference_mode()
def agreement(model, data):
    correct = Counter()
    total = Counter(data["kinds"])
    model.eval()
    for start in range(0, len(data["targets"]), 64):
        sl = slice(start, start + 64)
        pred = model(*(x[sl] for x in data["inputs"]))[0].argmax(1)
        for key, ok in zip(data["kinds"][sl], pred == data["targets"][sl], strict=True):
            correct[key] += int(ok)
    return {
        "correct": sum(correct.values()),
        "total": sum(total.values()),
        "by_action": {k: [correct[k], n] for k, n in total.items()},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", required=True, type=Path)
    parser.add_argument("--dataset", required=True, type=Path)
    parser.add_argument("--model", nargs=2, required=True, metavar=("PATH", "SHA256"))
    args = parser.parse_args()
    data = torch.load(args.dataset, map_location="cpu", weights_only=True)
    ck = verified_checkpoint(Path(args.model[0]).read_bytes(), args.model[1])
    if set(ck.get("training_seeds", [])).intersection(data["seeds"].tolist()):
        raise ValueError("Overlapping evaluation examples")
    catalog = CardCatalog.from_json_file(args.catalog)
    model = initialize(ck, catalog, "finetune")
    print(json.dumps(agreement(model, data)))


if __name__ == "__main__":
    main()
