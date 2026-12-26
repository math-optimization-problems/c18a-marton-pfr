module

public import MartonPFR.CertInner.Table
import MartonPFR.CertInner.OrdSources39Data

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR MartonPFR.Certificate MartonPFR.BinaryRows

private theorem ordTable_c0_sz : ordTable_c0.size = 32 := rfl
private theorem ordTable_c1_sz : ordTable_c1.size = 32 := rfl
private theorem ordTable_c2_sz : ordTable_c2.size = 32 := rfl
private theorem ordTable_c3_sz : ordTable_c3.size = 32 := rfl
private theorem ordTable_c4_sz : ordTable_c4.size = 32 := rfl
private theorem ordTable_c5_sz : ordTable_c5.size = 32 := rfl
private theorem ordTable_c6_sz : ordTable_c6.size = 32 := rfl
private theorem ordTable_c7_sz : ordTable_c7.size = 32 := rfl
private theorem ordTable_c8_sz : ordTable_c8.size = 32 := rfl
private theorem ordTable_c9_sz : ordTable_c9.size = 32 := rfl
private theorem ordTable_c10_sz : ordTable_c10.size = 32 := rfl
private theorem ordTable_c11_sz : ordTable_c11.size = 32 := rfl
private theorem ordTable_c12_sz : ordTable_c12.size = 32 := rfl
private theorem ordTable_c13_sz : ordTable_c13.size = 32 := rfl
private theorem ordTable_c14_sz : ordTable_c14.size = 32 := rfl
private theorem ordTable_c15_sz : ordTable_c15.size = 32 := rfl
private theorem ordTable_c16_sz : ordTable_c16.size = 32 := rfl
private theorem ordTable_c17_sz : ordTable_c17.size = 32 := rfl
private theorem ordTable_c18_sz : ordTable_c18.size = 32 := rfl
private theorem ordTable_c19_sz : ordTable_c19.size = 32 := rfl
private theorem ordTable_c20_sz : ordTable_c20.size = 32 := rfl
private theorem ordTable_c21_sz : ordTable_c21.size = 32 := rfl
private theorem ordTable_c22_sz : ordTable_c22.size = 32 := rfl
private theorem ordTable_c23_sz : ordTable_c23.size = 9 := rfl

private theorem ordTable_size_fast : ordTable.size = 745 := by
  unfold ordTable
  simp only [Array.size_append, ordTable_c0_sz, ordTable_c1_sz, ordTable_c2_sz, ordTable_c3_sz, ordTable_c4_sz, ordTable_c5_sz, ordTable_c6_sz, ordTable_c7_sz, ordTable_c8_sz, ordTable_c9_sz, ordTable_c10_sz, ordTable_c11_sz, ordTable_c12_sz, ordTable_c13_sz, ordTable_c14_sz, ordTable_c15_sz, ordTable_c16_sz, ordTable_c17_sz, ordTable_c18_sz, ordTable_c19_sz, ordTable_c20_sz, ordTable_c21_sz, ordTable_c22_sz, ordTable_c23_sz]

@[expose] public def ordGet (j : Nat) : Option OrdinaryColumn :=
  match j / 32 with
  | 0 => ordTable_c0[j % 32]?
  | 1 => ordTable_c1[j % 32]?
  | 2 => ordTable_c2[j % 32]?
  | 3 => ordTable_c3[j % 32]?
  | 4 => ordTable_c4[j % 32]?
  | 5 => ordTable_c5[j % 32]?
  | 6 => ordTable_c6[j % 32]?
  | 7 => ordTable_c7[j % 32]?
  | 8 => ordTable_c8[j % 32]?
  | 9 => ordTable_c9[j % 32]?
  | 10 => ordTable_c10[j % 32]?
  | 11 => ordTable_c11[j % 32]?
  | 12 => ordTable_c12[j % 32]?
  | 13 => ordTable_c13[j % 32]?
  | 14 => ordTable_c14[j % 32]?
  | 15 => ordTable_c15[j % 32]?
  | 16 => ordTable_c16[j % 32]?
  | 17 => ordTable_c17[j % 32]?
  | 18 => ordTable_c18[j % 32]?
  | 19 => ordTable_c19[j % 32]?
  | 20 => ordTable_c20[j % 32]?
  | 21 => ordTable_c21[j % 32]?
  | 22 => ordTable_c22[j % 32]?
  | 23 => ordTable_c23[j % 32]?
  | _ => none

public theorem ordGet_eq (j : Nat) : ordGet j = ordTable[j]? := by
  unfold ordGet
  match hq : j / 32 with
  | 0 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 0 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c0 (j % 32) hr).symm
  | 1 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 32 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c1 (j % 32) hr).symm
  | 2 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 64 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c2 (j % 32) hr).symm
  | 3 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 96 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c3 (j % 32) hr).symm
  | 4 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 128 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c4 (j % 32) hr).symm
  | 5 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 160 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c5 (j % 32) hr).symm
  | 6 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 192 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c6 (j % 32) hr).symm
  | 7 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 224 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c7 (j % 32) hr).symm
  | 8 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 256 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c8 (j % 32) hr).symm
  | 9 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 288 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c9 (j % 32) hr).symm
  | 10 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 320 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c10 (j % 32) hr).symm
  | 11 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 352 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c11 (j % 32) hr).symm
  | 12 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 384 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c12 (j % 32) hr).symm
  | 13 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 416 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c13 (j % 32) hr).symm
  | 14 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 448 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c14 (j % 32) hr).symm
  | 15 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 480 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c15 (j % 32) hr).symm
  | 16 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 512 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c16 (j % 32) hr).symm
  | 17 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 544 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c17 (j % 32) hr).symm
  | 18 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 576 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c18 (j % 32) hr).symm
  | 19 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 608 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c19 (j % 32) hr).symm
  | 20 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 640 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c20 (j % 32) hr).symm
  | 21 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 672 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c21 (j % 32) hr).symm
  | 22 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 704 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (ordTable_get_c22 (j % 32) hr).symm
  | 23 =>
    by_cases hr : j % 32 < 9
    · have hj : j = 736 + j % 32 := by omega
      conv_rhs => rw [hj]
      exact (ordTable_get_c23 (j % 32) hr).symm
    · have h1 : ordTable_c23[j % 32]? = none := Array.getElem?_eq_none (by rw [ordTable_c23_sz]; omega)
      have h2 : ordTable[j]? = none := Array.getElem?_eq_none (by rw [ordTable_size_fast]; omega)
      simp only [h1, h2]
  | _ + 24 =>
    have h2 : ordTable[j]? = none := Array.getElem?_eq_none (by rw [ordTable_size_fast]; omega)
    exact h2.symm


private theorem shTable_c0_sz : shTable_c0.size = 32 := rfl
private theorem shTable_c1_sz : shTable_c1.size = 32 := rfl
private theorem shTable_c2_sz : shTable_c2.size = 32 := rfl
private theorem shTable_c3_sz : shTable_c3.size = 32 := rfl
private theorem shTable_c4_sz : shTable_c4.size = 32 := rfl
private theorem shTable_c5_sz : shTable_c5.size = 32 := rfl
private theorem shTable_c6_sz : shTable_c6.size = 32 := rfl
private theorem shTable_c7_sz : shTable_c7.size = 32 := rfl
private theorem shTable_c8_sz : shTable_c8.size = 32 := rfl
private theorem shTable_c9_sz : shTable_c9.size = 32 := rfl
private theorem shTable_c10_sz : shTable_c10.size = 32 := rfl
private theorem shTable_c11_sz : shTable_c11.size = 32 := rfl
private theorem shTable_c12_sz : shTable_c12.size = 32 := rfl
private theorem shTable_c13_sz : shTable_c13.size = 32 := rfl
private theorem shTable_c14_sz : shTable_c14.size = 32 := rfl
private theorem shTable_c15_sz : shTable_c15.size = 32 := rfl
private theorem shTable_c16_sz : shTable_c16.size = 32 := rfl
private theorem shTable_c17_sz : shTable_c17.size = 32 := rfl
private theorem shTable_c18_sz : shTable_c18.size = 32 := rfl
private theorem shTable_c19_sz : shTable_c19.size = 32 := rfl
private theorem shTable_c20_sz : shTable_c20.size = 32 := rfl
private theorem shTable_c21_sz : shTable_c21.size = 32 := rfl
private theorem shTable_c22_sz : shTable_c22.size = 32 := rfl
private theorem shTable_c23_sz : shTable_c23.size = 9 := rfl

private theorem shTable_size_fast : shTable.size = 745 := by
  unfold shTable
  simp only [Array.size_append, shTable_c0_sz, shTable_c1_sz, shTable_c2_sz, shTable_c3_sz, shTable_c4_sz, shTable_c5_sz, shTable_c6_sz, shTable_c7_sz, shTable_c8_sz, shTable_c9_sz, shTable_c10_sz, shTable_c11_sz, shTable_c12_sz, shTable_c13_sz, shTable_c14_sz, shTable_c15_sz, shTable_c16_sz, shTable_c17_sz, shTable_c18_sz, shTable_c19_sz, shTable_c20_sz, shTable_c21_sz, shTable_c22_sz, shTable_c23_sz]

@[expose] public def shGet (j : Nat) : Option SharedColumn :=
  match j / 32 with
  | 0 => shTable_c0[j % 32]?
  | 1 => shTable_c1[j % 32]?
  | 2 => shTable_c2[j % 32]?
  | 3 => shTable_c3[j % 32]?
  | 4 => shTable_c4[j % 32]?
  | 5 => shTable_c5[j % 32]?
  | 6 => shTable_c6[j % 32]?
  | 7 => shTable_c7[j % 32]?
  | 8 => shTable_c8[j % 32]?
  | 9 => shTable_c9[j % 32]?
  | 10 => shTable_c10[j % 32]?
  | 11 => shTable_c11[j % 32]?
  | 12 => shTable_c12[j % 32]?
  | 13 => shTable_c13[j % 32]?
  | 14 => shTable_c14[j % 32]?
  | 15 => shTable_c15[j % 32]?
  | 16 => shTable_c16[j % 32]?
  | 17 => shTable_c17[j % 32]?
  | 18 => shTable_c18[j % 32]?
  | 19 => shTable_c19[j % 32]?
  | 20 => shTable_c20[j % 32]?
  | 21 => shTable_c21[j % 32]?
  | 22 => shTable_c22[j % 32]?
  | 23 => shTable_c23[j % 32]?
  | _ => none

public theorem shGet_eq (j : Nat) : shGet j = shTable[j]? := by
  unfold shGet
  match hq : j / 32 with
  | 0 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 0 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c0 (j % 32) hr).symm
  | 1 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 32 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c1 (j % 32) hr).symm
  | 2 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 64 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c2 (j % 32) hr).symm
  | 3 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 96 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c3 (j % 32) hr).symm
  | 4 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 128 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c4 (j % 32) hr).symm
  | 5 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 160 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c5 (j % 32) hr).symm
  | 6 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 192 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c6 (j % 32) hr).symm
  | 7 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 224 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c7 (j % 32) hr).symm
  | 8 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 256 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c8 (j % 32) hr).symm
  | 9 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 288 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c9 (j % 32) hr).symm
  | 10 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 320 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c10 (j % 32) hr).symm
  | 11 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 352 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c11 (j % 32) hr).symm
  | 12 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 384 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c12 (j % 32) hr).symm
  | 13 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 416 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c13 (j % 32) hr).symm
  | 14 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 448 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c14 (j % 32) hr).symm
  | 15 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 480 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c15 (j % 32) hr).symm
  | 16 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 512 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c16 (j % 32) hr).symm
  | 17 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 544 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c17 (j % 32) hr).symm
  | 18 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 576 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c18 (j % 32) hr).symm
  | 19 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 608 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c19 (j % 32) hr).symm
  | 20 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 640 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c20 (j % 32) hr).symm
  | 21 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 672 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c21 (j % 32) hr).symm
  | 22 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 704 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (shTable_get_c22 (j % 32) hr).symm
  | 23 =>
    by_cases hr : j % 32 < 9
    · have hj : j = 736 + j % 32 := by omega
      conv_rhs => rw [hj]
      exact (shTable_get_c23 (j % 32) hr).symm
    · have h1 : shTable_c23[j % 32]? = none := Array.getElem?_eq_none (by rw [shTable_c23_sz]; omega)
      have h2 : shTable[j]? = none := Array.getElem?_eq_none (by rw [shTable_size_fast]; omega)
      simp only [h1, h2]
  | _ + 24 =>
    have h2 : shTable[j]? = none := Array.getElem?_eq_none (by rw [shTable_size_fast]; omega)
    exact h2.symm


@[expose] public def matchOrdEntropyF (f : Nat → Option OrdinaryColumn) (j n c : Nat) (b : Array Nat) : Bool :=
  match f j with
  | some (.entropy n' c' b') => n' == n && c' == c && arrEq b' b
  | _ => false

@[expose] public def matchOrdPotentialF (f : Nat → Option OrdinaryColumn) (j n c : Nat) (b : Array Nat) (v : Nat) : Bool :=
  match f j with
  | some (.potential n' c' b' v') => n' == n && c' == c && arrEq b' b && v' == v
  | _ => false

@[expose] public def ordEntCheckF (f : Nat → Option OrdinaryColumn) (n src : Nat) : OrdinaryEntropy → Bool
  | .empty => true
  | .singleton k => decide (k < n)
  | .singletons ks => strictDecBound n ks.toList
  | .column j c b w => w.checkFast && SourceFamily.preservesTypesFast src c b w.positions &&
      matchOrdEntropyF f j w.positions.size c w.canonical &&
      (w.width == n) && (w.raw.size == w.canonical.size)
  | .split b m l r => ordEntCheckF f n src l && ordEntCheckF f n src r && insideMask m b.left && outsideMask m b.right && b.checkFast &&
      arrEq b.left l.raw && arrEq b.right r.raw && (b.top.size == b.left.size + b.right.size)

@[expose] public def ordFlagCheckF (f : Nat → Option OrdinaryColumn) (n c : Nat) (w : OrdinaryFlagEntropy) : Bool :=
  ordEntCheckF f n c w.base && ordEntCheckF f n c w.top &&
  reconstructsFast (w.base.raw.push w.output) w.top.raw w.forward &&
  reconstructsFast w.top.raw (w.base.raw.push w.output) w.backward &&
  decide (w.top.raw.size = w.base.raw.size + 1)

@[expose] public def ordPotCheckF (f : Nat → Option OrdinaryColumn) (n src : Nat) : OrdinaryPotential → Bool
  | .singleton k => decide (k < n)
  | .column j c b w => w.checkFast && SourceFamily.preservesTypesFast src c b w.positions &&
      matchOrdPotentialF f j w.positions.size c w.canonical w.output && (w.width == n)
  | .trim whole kept w child => ordFlagCheckF f n src whole && ordFlagCheckF f n src kept && ordPotCheckF f n src child &&
      sameRow whole.terms kept.terms && w.checkFast &&
      arrEq w.w whole.base.raw && arrEq w.z kept.base.raw && arrEq child.base kept.base.raw &&
      (w.v == whole.output) && ((w.v ^^^ w.shift) == kept.output) && (child.output == kept.output)

@[expose] public def ordSyntaxF (f : Nat → Option OrdinaryColumn) (n c : Nat) :
    ObservationSyntax OrdinaryEntropy OrdinaryFlagEntropy OrdinaryPotential where
  basis := OrdinaryEntropy.raw
  eTerms := OrdinaryEntropy.terms
  eCheck := ordEntCheckF f n c
  fBase := fun w => w.base.raw
  fOut := OrdinaryFlagEntropy.output
  fTerms := OrdinaryFlagEntropy.terms
  fCheck := ordFlagCheckF f n c
  vBase := OrdinaryPotential.base
  vOut := OrdinaryPotential.output
  vTerms := OrdinaryPotential.terms
  vCheck := ordPotCheckF f n c

@[expose] public def ordDistCheckF (f : Nat → Option OrdinaryColumn) (w : OrdinaryDistance) : Bool :=
  ordFlagCheckF f w.width w.colors w.first && ordFlagCheckF f w.width w.colors w.second && ordFlagCheckF f w.width w.colors w.combined &&
  insideMask w.mask (w.first.base.raw.push w.first.output) &&
  outsideMask w.mask (w.second.base.raw.push w.second.output) && w.pair.checkFast && w.left.witness.checkFast && w.right.witness.checkFast &&
  SourceFamily.preservesTypesFast w.colors w.left.targetColors false w.left.witness.positions &&
  SourceFamily.preservesTypesFast w.colors w.right.targetColors false w.right.witness.positions &&
  (w.left.witness.width == w.width) && (w.right.witness.width == w.width) &&
  arrEq w.pair.left w.first.base.raw && arrEq w.pair.right w.second.base.raw &&
  arrEq w.pair.top w.combined.base.raw && (w.combined.output == (w.first.output ^^^ w.second.output)) &&
  arrEq w.left.witness.raw w.first.base.raw && (w.left.witness.sourceOutput == w.first.output) &&
  arrEq w.right.witness.raw w.second.base.raw && (w.right.witness.sourceOutput == w.second.output)

@[expose] public def ordFeeCheckF (f : Nat → Option OrdinaryColumn) (w : OrdinaryFee) : Bool :=
  ordFlagCheckF f w.key.width w.key.colors w.ent && ordPotCheckF f w.key.width w.key.colors w.pot &&
  arrEq w.ent.base.raw w.key.rows && (w.ent.output == w.key.output) &&
  arrEq w.pot.base w.key.rows && (w.pot.output == w.key.output)

@[expose] public def ordInvCheckF (f : Nat → Option OrdinaryColumn) : OrdinaryInverse → Bool
  | .general l r d => ordFeeCheckF f l && ordFeeCheckF f r && ordDistCheckF f d && d.left.key.eqFast l.key && d.right.key.eqFast r.key
  | .mix p q l r ff fg gg => ordFeeCheckF f l && ordFeeCheckF f r && ordDistCheckF f ff && ordDistCheckF f fg && ordDistCheckF f gg &&
      decide (0 < p + q) && ff.left.key.eqFast l.key && ff.right.key.eqFast l.key &&
      fg.left.key.eqFast l.key && fg.right.key.eqFast r.key && gg.left.key.eqFast r.key && gg.right.key.eqFast r.key

@[expose] public def ordCheckF (f : Nat → Option OrdinaryColumn) : OrdinarySource → Bool
  | .rule n c w => w.check (ordSyntaxF f n c)
  | .inverse w => ordInvCheckF f w

private theorem ordEntCheckF_eq (f : Nat → Option OrdinaryColumn) (t : Array OrdinaryColumn)
    (hf : ∀ j, f j = t[j]?) (n src : Nat) (v : OrdinaryEntropy) :
    ordEntCheckF f n src v = v.check t n src := by
  induction v with
  | empty => rfl
  | singleton _ => rfl
  | singletons _ => rfl
  | column j c b w =>
    simp only [ordEntCheckF, OrdinaryEntropy.check, matchOrdEntropyF, matchOrdEntropy, hf]
    cases t[j]? with | none => rfl | some col => cases col <;> rfl
  | split b m l r ihl ihr =>
    simp only [ordEntCheckF, OrdinaryEntropy.check, ihl, ihr]

private theorem ordFlagCheckF_eq (f : Nat → Option OrdinaryColumn) (t : Array OrdinaryColumn)
    (hf : ∀ j, f j = t[j]?) (n c : Nat) (w : OrdinaryFlagEntropy) :
    ordFlagCheckF f n c w = w.check t n c := by
  simp only [ordFlagCheckF, OrdinaryFlagEntropy.check, ordEntCheckF_eq f t hf]

private theorem ordPotCheckF_eq (f : Nat → Option OrdinaryColumn) (t : Array OrdinaryColumn)
    (hf : ∀ j, f j = t[j]?) (n src : Nat) (v : OrdinaryPotential) :
    ordPotCheckF f n src v = v.check t n src := by
  induction v with
  | singleton _ => rfl
  | column j c b w =>
    simp only [ordPotCheckF, OrdinaryPotential.check, matchOrdPotentialF, matchOrdPotential, hf]
    cases t[j]? with | none => rfl | some col => cases col <;> rfl
  | trim whole kept w child ih =>
    simp only [ordPotCheckF, OrdinaryPotential.check, ordFlagCheckF_eq f t hf, ih]

private theorem ordSyntaxF_eq (f : Nat → Option OrdinaryColumn) (t : Array OrdinaryColumn)
    (hf : ∀ j, f j = t[j]?) (n c : Nat) :
    ordSyntaxF f n c = ordinarySyntax t n c := by
  unfold ordSyntaxF ordinarySyntax
  congr 1
  · funext v; exact ordEntCheckF_eq f t hf n c v
  · funext v; exact ordFlagCheckF_eq f t hf n c v
  · funext v; exact ordPotCheckF_eq f t hf n c v

private theorem ordCheckF_eq (f : Nat → Option OrdinaryColumn) (t : Array OrdinaryColumn)
    (hf : ∀ j, f j = t[j]?) (s : OrdinarySource) :
    ordCheckF f s = s.check t := by
  cases s with
  | rule n c w =>
    simp only [ordCheckF, OrdinarySource.check, ordSyntaxF_eq f t hf]
  | inverse w =>
    cases w <;>
      simp only [ordCheckF, OrdinarySource.check, ordInvCheckF, OrdinaryInverse.check,
        ordFeeCheckF, OrdinaryFee.check, ordDistCheckF, OrdinaryDistance.check,
        ordFlagCheckF_eq f t hf, ordPotCheckF_eq f t hf]

public theorem ordCheck_of_fast (s : OrdinarySource) (h : ordCheckF ordGet s = true) :
    s.check ordTable = true := by
  rw [← ordCheckF_eq ordGet ordTable ordGet_eq s]
  exact h

@[expose] public def shEntCheckF (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn) (n : Nat) : SharedEntropy → Bool
  | .empty => true
  | .single b => b.check n 1 && decide (b.code.canonical = #[2])
  | .column j m b => b.check n m && decide (fs j = some (.entropy m b.code.canonical))
  | .label a p fw bw => ordEntCheckF fo n 0 p && reconstructsFast a ((evenRows p.raw).push 1) fw &&
      reconstructsFast ((evenRows p.raw).push 1) a bw && decide (a.size = p.raw.size + 1)

@[expose] public def shFlagCheckF (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn) (n : Nat) (u : SharedFlagEntropy) : Bool :=
  shEntCheckF fo fs n u.base && shEntCheckF fo fs n u.top &&
  reconstructsFast (u.base.raw.push u.output) u.top.raw u.forward &&
  reconstructsFast u.top.raw (u.base.raw.push u.output) u.backward && decide (u.top.raw.size = u.base.raw.size + 1)

@[expose] public def shPotCheckF (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn) (n : Nat) : SharedPotential → Bool
  | .column j m a v mask d => d.checkFast && decide (d.toCodeWitness.keepsLabel ∧ d.width = n + 1 ∧ d.positions.size = m + 1 ∧
      shearRows n mask a = d.raw ∧ shearMask n mask v = d.sourceOutput ∧ fs j = some (.potential m d.canonical d.output))
  | .label a v p fw bw l r => ordPotCheckF fo n 0 p && reconstructsFast a ((evenRows p.base).push 1) fw &&
      reconstructsFast ((evenRows p.base).push 1) a bw && decide (
        combine a l = v ^^^ (2 * p.output) ∧ combine ((evenRows p.base).push 1) r = (2 * p.output) ^^^ v)

@[expose] public def shSyntaxF (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn) (n : Nat) :
    ObservationSyntax SharedEntropy SharedFlagEntropy SharedPotential where
  basis := SharedEntropy.raw
  eTerms := SharedEntropy.terms
  eCheck := shEntCheckF fo fs n
  fBase := fun u => u.base.raw
  fOut := SharedFlagEntropy.output
  fTerms := SharedFlagEntropy.terms
  fCheck := shFlagCheckF fo fs n
  vBase := SharedPotential.base
  vOut := SharedPotential.output
  vTerms := SharedPotential.terms
  vCheck := shPotCheckF fo fs n

@[expose] public def shCheckF (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn) : SharedSource → Bool
  | .rule n w => w.check (shSyntaxF fo fs n)
  | .drop n h g => shEntCheckF fo fs n h && ordEntCheckF fo n 0 g && decide (h.raw = evenRows g.raw)
  | .cluster _ j k h => shEntCheckF fo fs 2 h && decide (h.raw = #[4, 2] ∧ fs j = some (.cluster #[18, 1]) ∧ fs k = some (.cluster #[18, 8, 4]))

private theorem shEntCheckF_eq (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn)
    (o : Array OrdinaryColumn) (t : Array SharedColumn)
    (hfo : ∀ j, fo j = o[j]?) (hfs : ∀ j, fs j = t[j]?) (n : Nat) (v : SharedEntropy) :
    shEntCheckF fo fs n v = v.check o t n := by
  cases v with
  | empty => rfl
  | single _ => rfl
  | column j m b => simp only [shEntCheckF, SharedEntropy.check, hfs]
  | label a p fw bw => simp only [shEntCheckF, SharedEntropy.check, ordEntCheckF_eq fo o hfo]

private theorem shFlagCheckF_eq (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn)
    (o : Array OrdinaryColumn) (t : Array SharedColumn)
    (hfo : ∀ j, fo j = o[j]?) (hfs : ∀ j, fs j = t[j]?) (n : Nat) (u : SharedFlagEntropy) :
    shFlagCheckF fo fs n u = u.check o t n := by
  simp only [shFlagCheckF, SharedFlagEntropy.check, shEntCheckF_eq fo fs o t hfo hfs]

private theorem shPotCheckF_eq (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn)
    (o : Array OrdinaryColumn) (t : Array SharedColumn)
    (hfo : ∀ j, fo j = o[j]?) (hfs : ∀ j, fs j = t[j]?) (n : Nat) (v : SharedPotential) :
    shPotCheckF fo fs n v = v.check o t n := by
  cases v with
  | column j m a v mask d => simp only [shPotCheckF, SharedPotential.check, hfs]
  | label a v p fw bw l r => simp only [shPotCheckF, SharedPotential.check, ordPotCheckF_eq fo o hfo]

private theorem shSyntaxF_eq (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn)
    (o : Array OrdinaryColumn) (t : Array SharedColumn)
    (hfo : ∀ j, fo j = o[j]?) (hfs : ∀ j, fs j = t[j]?) (n : Nat) :
    shSyntaxF fo fs n = sharedSyntax o t n := by
  unfold shSyntaxF sharedSyntax
  congr 1
  · funext v; exact shEntCheckF_eq fo fs o t hfo hfs n v
  · funext u; exact shFlagCheckF_eq fo fs o t hfo hfs n u
  · funext v; exact shPotCheckF_eq fo fs o t hfo hfs n v

private theorem shCheckF_eq (fo : Nat → Option OrdinaryColumn) (fs : Nat → Option SharedColumn)
    (o : Array OrdinaryColumn) (t : Array SharedColumn)
    (hfo : ∀ j, fo j = o[j]?) (hfs : ∀ j, fs j = t[j]?) (s : SharedSource) :
    shCheckF fo fs s = s.check o t := by
  cases s with
  | rule n w => simp only [shCheckF, SharedSource.check, shSyntaxF_eq fo fs o t hfo hfs]
  | drop n h g => simp only [shCheckF, SharedSource.check, shEntCheckF_eq fo fs o t hfo hfs, ordEntCheckF_eq fo o hfo]
  | cluster up j k h => simp only [shCheckF, SharedSource.check, shEntCheckF_eq fo fs o t hfo hfs, hfs]

public theorem shCheck_of_fast (s : SharedSource) (h : shCheckF ordGet shGet s = true) :
    s.check ordTable shTable = true := by
  rw [← shCheckF_eq ordGet shGet ordTable shTable ordGet_eq shGet_eq s]
  exact h

end MartonPFR.CertInner
