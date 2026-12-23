# One bit of choice and periodic guards

[Section 14](../paper.pdf#page=42) · [Appendix C](../paper.pdf#page=58) · [Lean coverage](../formal/COVERAGE.md)

From the repository root, install the requirements with `python -m pip install -r requirements.txt` and run `python -B checks/verify.py`. Use Python 3.10 or later with assertions enabled. The driver compares both computed JSON objects with their saved values.

| Program | Reference output | Scope |
| --- | --- | --- |
| [one_bit.py](one_bit.py) | [one_bit.json](one_bit.json) | Tests four Boolean corners and eight real fibres. It enumerates 81 labelled graphs and checks closed walks through length five. |
| [periodic.py](periodic.py) | [periodic.json](periodic.json) | Uses exact arithmetic to explore rotations, periodic denominators, conjugate roots and Jordan blocks. |

These examples test specific constructions. They do not establish asymptotic space bounds or the general periodic guard theorem.
