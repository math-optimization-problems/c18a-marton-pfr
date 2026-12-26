# Marton's Conjecture (PFR) Constant `18a`: `C_18 <= 496771739 / 100000000`

Lean 4.36.0 formalization establishing the covering exponent upper bound

$$C_{18} \le \frac{496771739}{100000000} = 4.96771739 < \frac{124193}{25000} = 4.96772$$

for Marton's conjecture (Polynomial Freiman-Ruzsa) over $\mathbb{F}_2^n$
(`teorth/optimizationproblems`, `constants/18a.md`).

This improves upon the previous unstarred bound `4.97893775` (A. Houlberg,
`PALOMAR-2026-12-22-000138 v1`, `doi:10.5281/zenodo.25538970`) by `0.01122036`
and the previous starred bound `4.982289831*` (A. R. Iqbal, `[Iqb2026w]`) by
`0.014572441`. (In `teorth/optimizationproblems`, unstarred entries have a
verified formal proof; starred entries are reported without one.)

## Main Theorems

- `MartonPFR18a.marton_covering_18a`: for all `n : ℕ`, nonempty `A : Finset (Fin n → ZMod 2)`,
  and `K : ℝ` with `|A + A| ≤ K * |A|`, there exist `H : Submodule (ZMod 2) (Fin n → ZMod 2)`
  with `Nat.card H ≤ A.card` and `T : Finset (Fin n → ZMod 2)` with `A ⊆ T + H` and
  `|T| ≤ 2 * K ^ (496771739 / 100000000)`.
- `MartonPFR18a.marton_covering_rounded`: rounded corollary with exponent
  `124193 / 25000`.

## Certificate Summary

- **Outer KL descent chain** (`upper-bound-lean/MartonPFR/CertKL/`): `55` exact-rational
  contraction steps descending from `b_0 = 16` to `c_KL ≤ 396771739 / 100000000 = 3.96771739`.
- **Inner cyclic curve** (`upper-bound-lean/MartonPFR/CertInner/`): `159` exact-rational
  cyclic identities retained from MIT-licensed upstream work (`[Iqb2026w]`, `[Hou2026-18a]`);
  `kl_trial = 3982037 / 1000000` is only the reference scale inside `max 1 (β / klTrial)`,
  while the final exponent comes from the outer descent chain.
- `upper-bound-lean/Challenge.lean` contains two statement placeholders (`sorry`);
  `Solution.lean` and `MartonPFR/` contain zero `sorry` and rely only on
  `[propext, Classical.choice, Quot.sound]`.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake --wfail build MartonPFR Solution
```

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du. Released under the MIT License (`LICENSE`); see
`upper-bound-lean/ATTRIBUTION.md` for upstream MIT attributions (`[U2026]`,
`[Iqb2026w]`, `[Hou2026-18a]`).
