module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
Statement adapted from MIT-licensed work by Anders Houlberg (2026), Ali Uyar (2026),
and Rahim Iqbal (2026).
-/

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Challenge: Upper Bound `C_18 <= 496771739 / 100000000` on Marton's Conjecture (PFR) Constant

Uniform finite-set covering theorem implying the asymptotic upper bound
`C_18 <= 496771739 / 100000000 = 4.96771739` for `teorth/optimizationproblems`
constant `18a` (`constants/18a.md`): for every dimension `n`, every nonempty finite subset
`A ⊆ (Fin n → ZMod 2)`, and every real doubling parameter `K : ℝ` with `|A + A| ≤ K * |A|`,
there exist an `𝔽₂`-subspace `H : Submodule (ZMod 2) (Fin n → ZMod 2)` with `|H| ≤ |A|` and
a finite set of translates `T : Finset (Fin n → ZMod 2)` with `A ⊆ T + H` and
`|T| ≤ 2 * K ^ (496771739 / 100000000)`.
-/

open scoped Pointwise Classical

@[expose] public section

namespace MartonPFR18a

/-- Explicit covering theorem for Marton's conjecture (PFR) over `𝔽₂ⁿ`:
`C_18 ≤ 496771739 / 100000000 = 4.96771739`. -/
theorem marton_covering_18a (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ ((496771739 : ℝ) / 100000000) := by
  sorry

/-- Rounded corollary: `C_18 ≤ 124193 / 25000 = 4.96772`. -/
theorem marton_covering_rounded (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ ((124193 : ℝ) / 25000) := by
  sorry

end MartonPFR18a
