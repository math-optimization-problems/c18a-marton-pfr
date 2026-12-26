module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
Portions adapted from MIT-licensed work by Anders Houlberg (2026), Ali Uyar (2026),
and Rahim Iqbal (2026).
-/

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MartonPFR

open scoped Pointwise Classical

@[expose] public section

namespace MartonPFR18a

theorem marton_covering_18a (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ ((496771739 : ℝ) / 100000000) := by
  have hkl : MartonPFR.UniversalKL ((396771739 : ℝ) / 100000000) :=
    MartonPFR.universal_kl_bound
  have h := MartonPFR.covering_subspace_of_universal_kl (by norm_num) hkl n A hA K hK
  convert h using 4
  norm_num

theorem marton_covering_rounded (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ ((124193 : ℝ) / 25000) := by
  have hkl : MartonPFR.UniversalKL ((99193 : ℝ) / 25000) :=
    MartonPFR.universal_kl_bound.mono (by norm_num)
  have h := MartonPFR.covering_subspace_of_universal_kl (by norm_num) hkl n A hA K hK
  convert h using 4
  norm_num

end MartonPFR18a
