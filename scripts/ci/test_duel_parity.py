"""Regression checks for the first divergence reported by the release gate."""

import unittest

from duel_parity import compare


class ParityTests(unittest.TestCase):
    def test_first_difference(self):
        rows = [
            "@seat 0",
            "v\tsetup",
            "@seat 1",
            "v\tsetup",
            "@events []",
            "@seat 0",
            "v\tactionPhase",
            "@seat 1",
            "a\t0\tpass",
            "@events []",
        ]
        compare(rows, rows.copy(), "same")
        for i, expected in [
            (3, "0, seat 1, row v"),
            (4, "1, seat -, row @events"),
            (8, "1, seat 1, row a"),
            (9, "2, seat -, row @events"),
        ]:
            with self.subTest(index=i):
                with self.assertRaisesRegex(ValueError, "step " + expected):
                    compare(rows, rows[:i] + ["bad", "another error"], "changed")
                with self.assertRaisesRegex(ValueError, "step " + expected):
                    compare(rows, rows[:i], "truncated")


if __name__ == "__main__":
    unittest.main()
