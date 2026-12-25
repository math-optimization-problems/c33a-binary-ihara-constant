# Binary Ihara Constant `A(2)` Lower Bound (`C_33a`)

Lean 4.36.0 formalization proving:

```
A(2) >= 3323069989462289682259517650700861430 / 9299181903665826809883001447119432389
     ≈ 0.357350788906742815
```

Prior bounds in `teorth/optimizationproblems` (snapshot 2026-12-25): unstarred `0.31878` and starred degree-8 `0.357350457*` (`spiderduckpig/binary-ihara`, commit `7e4ddc8ab6fab79b7819471c993e946e16a5ea4d`, Apache-2.0). This degree-nine construction improves on the unstarred bound by `≈ +0.03857` and on the starred degree-8 bound by `≈ +3.32 × 10⁻⁷`.

The construction extends the degree-eight binary tower framework with a periodic 40-group binary cut of period 118 and shift 78 (`t = 984/2281`), a 57-slot double-letter frame (`UnitDistance.Ihara.Nine.Signatures.DoublePairing`), a 37-slot side frame (`UnitDistance.Ihara.Nine.Signatures.SidePairing`), and six precision-9 raw relation templates verified via the 4,908-entry exact memo table in `UnitDistance.Ihara.Nine.Raw.Memo`.

## Structure

- `Challenge.lean` — standalone problem statement (`BinaryIhara.lower_bound`, 1 placeholder `sorry`, zero local imports).
- `Solution.lean` — proof of `BinaryIhara.lower_bound` (0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `UnitDistance/Ihara/Nine/` — 131 degree-nine modules replacing the 98 degree-eight modules.
- `UnitDistance/Upstream/Yamaguchi/` — 67 valuation and ramification modules ported from Naganori Yamaguchi's `SawinTotallyRealTowers` (`3a455e1aa9140dbbe7b7d68f508392a69c86d0f4`, Apache-2.0).
- `UnitDistance/`, `Ihara/` — pruned transitive dependency closure from `spiderduckpig/binary-ihara` (`860` `.lean` files total; `858` excluding `Challenge.lean` and `Solution.lean`).

## Build

```sh
lake exe cache get
lake build Challenge Solution
```

## AI Assistance

Prepared with AI assistance.

## License

Derived from `spiderduckpig/binary-ihara` (Copyright Brian Yu and upstream contributors, Apache-2.0) and Naganori Yamaguchi's `SawinTotallyRealTowers` (Apache-2.0); see [`NOTICE`](NOTICE) and repository root [`../LICENSE`](../LICENSE). Modifications Copyright (c) 2026 G. Du, released under Apache-2.0.
