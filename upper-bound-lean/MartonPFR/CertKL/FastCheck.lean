module

public import MartonPFR.CertKL.Table

open Convexity
open scoped Classical

namespace MartonPFR.CertKL
open MartonPFR MartonPFR.Certificate MartonPFR.BinaryRows

private theorem klTable_c0_sz : klTable_c0.size = 32 := rfl
private theorem klTable_c1_sz : klTable_c1.size = 32 := rfl
private theorem klTable_c2_sz : klTable_c2.size = 32 := rfl
private theorem klTable_c3_sz : klTable_c3.size = 32 := rfl
private theorem klTable_c4_sz : klTable_c4.size = 32 := rfl
private theorem klTable_c5_sz : klTable_c5.size = 32 := rfl
private theorem klTable_c6_sz : klTable_c6.size = 32 := rfl
private theorem klTable_c7_sz : klTable_c7.size = 32 := rfl
private theorem klTable_c8_sz : klTable_c8.size = 32 := rfl
private theorem klTable_c9_sz : klTable_c9.size = 32 := rfl
private theorem klTable_c10_sz : klTable_c10.size = 32 := rfl
private theorem klTable_c11_sz : klTable_c11.size = 32 := rfl
private theorem klTable_c12_sz : klTable_c12.size = 9 := rfl

private theorem klTable_size_fast : klTable.size = 393 := by
  unfold klTable
  simp only [Array.size_append, klTable_c0_sz, klTable_c1_sz, klTable_c2_sz, klTable_c3_sz, klTable_c4_sz, klTable_c5_sz, klTable_c6_sz, klTable_c7_sz, klTable_c8_sz, klTable_c9_sz, klTable_c10_sz, klTable_c11_sz, klTable_c12_sz]

@[expose] public def klGet (j : Nat) : Option KLCoordinate :=
  match j / 32 with
  | 0 => klTable_c0[j % 32]?
  | 1 => klTable_c1[j % 32]?
  | 2 => klTable_c2[j % 32]?
  | 3 => klTable_c3[j % 32]?
  | 4 => klTable_c4[j % 32]?
  | 5 => klTable_c5[j % 32]?
  | 6 => klTable_c6[j % 32]?
  | 7 => klTable_c7[j % 32]?
  | 8 => klTable_c8[j % 32]?
  | 9 => klTable_c9[j % 32]?
  | 10 => klTable_c10[j % 32]?
  | 11 => klTable_c11[j % 32]?
  | 12 => klTable_c12[j % 32]?
  | _ => none

public theorem klGet_eq (j : Nat) : klGet j = klTable[j]? := by
  unfold klGet
  match hq : j / 32 with
  | 0 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 0 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c0 (j % 32) hr).symm
  | 1 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 32 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c1 (j % 32) hr).symm
  | 2 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 64 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c2 (j % 32) hr).symm
  | 3 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 96 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c3 (j % 32) hr).symm
  | 4 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 128 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c4 (j % 32) hr).symm
  | 5 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 160 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c5 (j % 32) hr).symm
  | 6 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 192 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c6 (j % 32) hr).symm
  | 7 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 224 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c7 (j % 32) hr).symm
  | 8 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 256 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c8 (j % 32) hr).symm
  | 9 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 288 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c9 (j % 32) hr).symm
  | 10 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 320 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c10 (j % 32) hr).symm
  | 11 =>
    have hr : j % 32 < 32 := Nat.mod_lt j (by omega)
    have hj : j = 352 + j % 32 := by omega
    conv_rhs => rw [hj]
    exact (klTable_get_c11 (j % 32) hr).symm
  | 12 =>
    by_cases hr : j % 32 < 9
    · have hj : j = 384 + j % 32 := by omega
      conv_rhs => rw [hj]
      exact (klTable_get_c12 (j % 32) hr).symm
    · have h1 : klTable_c12[j % 32]? = none := Array.getElem?_eq_none (by rw [klTable_c12_sz]; omega)
      have h2 : klTable[j]? = none := Array.getElem?_eq_none (by rw [klTable_size_fast]; omega)
      simp only [h1, h2]
  | _ + 13 =>
    have h2 : klTable[j]? = none := Array.getElem?_eq_none (by rw [klTable_size_fast]; omega)
    exact h2.symm


@[expose] public def entViewCheckF (f : Nat → Option KLCoordinate) : EntropyView → Bool
  | .empty _ => true
  | .singleton w => w.checkFast && decide (w.positions.size = 1 ∧ w.canonical = #[1] ∧ w.raw.size = 1)
  | .column i w => w.checkFast && decide (w.raw.size = w.canonical.size ∧
      ((f i).bind KLCoordinateCenter) = some (w.positions.size, w.canonical))
  | .split b m l r => b.checkFast && insideMask m b.left && outsideMask m b.right &&
      decide (b.left = l.raw ∧ b.right = r.raw ∧ l.width = r.width ∧ b.top.size = b.left.size + b.right.size) &&
      entViewCheckF f l && entViewCheckF f r

@[expose] public def flagViewCheckF (f : Nat → Option KLCoordinate) (v : FlagEntropyView) : Bool :=
  entViewCheckF f v.base && entViewCheckF f v.top &&
  reconstructsFast (v.base.raw.push v.output) v.top.raw v.forward &&
  reconstructsFast v.top.raw (v.base.raw.push v.output) v.backward && decide
    (v.top.width = v.base.width ∧ v.top.raw.size = v.base.raw.size + 1)

@[expose] public def projViewCheckF (f : Nat → Option KLCoordinate) : ProjectionView → Bool
  | .column i w => w.checkFast && decide (f i = some (.projection w.positions.size w.canonical w.output))
  | .fresh n k w => w.checkFast && decide (k < n ∧ w.v = 2 ^ k) && outsideMask (2 ^ k) w.w
  | .trim whole kept w child => flagViewCheckF f whole && flagViewCheckF f kept && projViewCheckF f child &&
      sameRow whole.terms kept.terms && w.checkFast && decide (w.w = whole.base.raw ∧
        w.z = kept.base.raw ∧ w.v = whole.output ∧ w.v ^^^ w.shift = kept.output ∧
        kept.base.width = whole.base.width ∧ child.width = kept.base.width ∧
        child.base = kept.base.raw ∧ child.output = kept.output)

@[expose] public def distViewCheckF (f : Nat → Option KLCoordinate) (w : DistanceView) : Bool :=
  flagViewCheckF f w.first && flagViewCheckF f w.second && flagViewCheckF f w.combined &&
  insideMask w.mask (w.first.base.raw.push w.first.output) &&
  outsideMask w.mask (w.second.base.raw.push w.second.output) && w.pair.checkFast && w.leftCopy.checkFast && w.rightCopy.checkFast && decide
    (w.pair.left = w.first.base.raw ∧ w.pair.right = w.second.base.raw ∧
     w.pair.top = w.combined.base.raw ∧ w.combined.output = w.first.output ^^^ w.second.output ∧
     w.leftCopy.raw = w.first.base.raw ∧ w.leftCopy.sourceOutput = w.first.output ∧
     w.rightCopy.raw = w.second.base.raw ∧ w.rightCopy.sourceOutput = w.second.output ∧
     w.second.base.width = w.first.base.width ∧ w.combined.base.width = w.first.base.width ∧
     w.leftCopy.width = w.first.base.width ∧ w.rightCopy.width = w.first.base.width)

@[expose] public def klRowCheckF (f : Nat → Option KLCoordinate) : KLRowWitness → Bool
  | .shannon b l r i u => entViewCheckF f l && entViewCheckF f r && entViewCheckF f i && entViewCheckF f u && b.checkFast && decide
      (b.w = l.raw ∧ b.z = r.raw ∧ b.i = i.raw ∧ b.u = u.raw ∧
        r.width = l.width ∧ i.width = l.width ∧ u.width = l.width)
  | .positive v => projViewCheckF f v
  | .coarsen w g c => projViewCheckF f g && projViewCheckF f c && w.checkFast && decide (w.w = g.base ∧
      w.z = c.base ∧ w.v = g.output ∧ w.v ^^^ w.shift = c.output ∧ c.width = g.width)
  | .bridge b l r e u => projViewCheckF f l && projViewCheckF f r && flagViewCheckF f e && flagViewCheckF f u && b.checkFast && decide
      (b.left = l.base ∧ b.right = r.base ∧ b.v = l.output ∧ b.u = r.output ∧
        e.base.raw = r.base ∧ e.output = r.output ∧ u.base.raw = b.common ∧ u.output = r.output ∧
        r.width = l.width ∧ e.base.width = l.width ∧ u.base.width = l.width)
  | .sum l r => klRowCheckF f l && klRowCheckF f r

@[expose] public def klCycCheckF (f : Nat → Option KLCoordinate) (w : KLCyclicWitness) : Bool :=
  flagViewCheckF f w.first && flagViewCheckF f w.second && flagViewCheckF f w.axis && flagViewCheckF f w.fine && projViewCheckF f w.projection && decide
    (0 < w.den ∧ f 0 = some .objective ∧
     w.second.base.raw = w.first.base.raw ∧ w.axis.base.raw = w.first.base.raw ∧
     w.second.output = w.axis.output ^^^ w.first.output ∧ w.fine.output = w.first.output ∧
     w.projection.base = w.fine.base.raw ∧ w.projection.output = w.first.output ∧
     w.second.base.width = w.first.base.width ∧ w.axis.base.width = w.first.base.width ∧
     w.fine.base.width = w.first.base.width ∧ w.projection.width = w.first.base.width ∧
     true) && reconstructsFast (w.first.base.raw.push w.axis.output) w.fine.base.raw w.forward &&
     reconstructsFast w.fine.base.raw (w.first.base.raw.push w.axis.output) w.backward

@[expose] public def klFeeCheckF (f : Nat → Option KLCoordinate) (u : KLFeeView) : Bool :=
  flagViewCheckF f u.entropyView && projViewCheckF f u.projection && decide
    (u.projection.width = u.key.width ∧ u.projection.base = u.key.rows ∧ u.projection.output = u.key.output)

@[expose] public def klInvCheckF (f : Nat → Option KLCoordinate) (w : KLInverseWitness) : Bool :=
  klFeeCheckF f w.first && klFeeCheckF f w.second && distViewCheckF f w.ff && distViewCheckF f w.fg && distViewCheckF f w.gg && decide
    (0 < w.denominator ∧ 0 < w.p + w.q ∧ f 0 = some .objective ∧
     w.ff.left = w.first.key ∧ w.ff.right = w.first.key ∧
     w.fg.left = w.first.key ∧ w.fg.right = w.second.key ∧
     w.gg.left = w.second.key ∧ w.gg.right = w.second.key)

@[expose] public def klCheckF (f : Nat → Option KLCoordinate) : KLSource → Bool
  | .elementary w => klRowCheckF f w
  | .cyclic w => klCycCheckF f w
  | .inverse w => klInvCheckF f w

private theorem entViewCheckF_eq (f : Nat → Option KLCoordinate) (t : Array KLCoordinate)
    (hf : ∀ j, f j = t[j]?) (e : EntropyView) :
    entViewCheckF f e = e.check t := by
  induction e with
  | empty _ => rfl
  | singleton _ => rfl
  | column i w => simp only [entViewCheckF, EntropyView.check, hf]
  | split b m l r ihl ihr => simp only [entViewCheckF, EntropyView.check, ihl, ihr]

private theorem flagViewCheckF_eq (f : Nat → Option KLCoordinate) (t : Array KLCoordinate)
    (hf : ∀ j, f j = t[j]?) (v : FlagEntropyView) :
    flagViewCheckF f v = v.check t := by
  simp only [flagViewCheckF, FlagEntropyView.check, entViewCheckF_eq f t hf]

private theorem projViewCheckF_eq (f : Nat → Option KLCoordinate) (t : Array KLCoordinate)
    (hf : ∀ j, f j = t[j]?) (v : ProjectionView) :
    projViewCheckF f v = v.check t := by
  induction v with
  | column i w => simp only [projViewCheckF, ProjectionView.check, hf]
  | fresh _ _ _ => rfl
  | trim whole kept w child ih =>
    simp only [projViewCheckF, ProjectionView.check, flagViewCheckF_eq f t hf, ih]

private theorem distViewCheckF_eq (f : Nat → Option KLCoordinate) (t : Array KLCoordinate)
    (hf : ∀ j, f j = t[j]?) (w : DistanceView) :
    distViewCheckF f w = w.check t := by
  simp only [distViewCheckF, DistanceView.check, flagViewCheckF_eq f t hf]

private theorem klRowCheckF_eq (f : Nat → Option KLCoordinate) (t : Array KLCoordinate)
    (hf : ∀ j, f j = t[j]?) (w : KLRowWitness) :
    klRowCheckF f w = w.check t := by
  induction w with
  | shannon _ _ _ _ _ => simp only [klRowCheckF, KLRowWitness.check, entViewCheckF_eq f t hf]
  | positive _ => simp only [klRowCheckF, KLRowWitness.check, projViewCheckF_eq f t hf]
  | coarsen _ _ _ => simp only [klRowCheckF, KLRowWitness.check, projViewCheckF_eq f t hf]
  | bridge _ _ _ _ _ => simp only [klRowCheckF, KLRowWitness.check, projViewCheckF_eq f t hf, flagViewCheckF_eq f t hf]
  | sum l r ihl ihr => simp only [klRowCheckF, KLRowWitness.check, ihl, ihr]

private theorem klCheckF_eq (f : Nat → Option KLCoordinate) (t : Array KLCoordinate)
    (hf : ∀ j, f j = t[j]?) (s : KLSource) :
    klCheckF f s = s.check t := by
  cases s with
  | elementary w => simp only [klCheckF, KLSource.check, klRowCheckF_eq f t hf]
  | cyclic w =>
    simp only [klCheckF, KLSource.check, klCycCheckF, KLCyclicWitness.check,
      flagViewCheckF_eq f t hf, projViewCheckF_eq f t hf, hf]
  | inverse w =>
    simp only [klCheckF, KLSource.check, klInvCheckF, KLInverseWitness.check,
      klFeeCheckF, KLFeeView.check, flagViewCheckF_eq f t hf, projViewCheckF_eq f t hf,
      distViewCheckF_eq f t hf, hf]

public theorem klCheck_of_fast (s : KLSource) (h : klCheckF klGet s = true) :
    s.check klTable = true := by
  rw [← klCheckF_eq klGet klTable klGet_eq s]
  exact h

end MartonPFR.CertKL
