module

public import MartonPFR.CertInner.CompiledLib
import MartonPFR.CertInner.CompiledProof0
import MartonPFR.CertInner.CompiledProof1
import MartonPFR.CertInner.CompiledProof2
import MartonPFR.CertInner.CompiledProof3
import MartonPFR.CertInner.CompiledProof4
import MartonPFR.CertInner.CompiledProof5
import MartonPFR.CertInner.OrdSources38

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

public theorem ordRowGet_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (i : Nat) (c : CompiledPN) (h : ordRowGet i = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  unfold ordRowGet at h
  match hd : Nat.div i 32 with
  | 0 => simp only [hd] at h; exact ordRowGet_0_sound τ ha lic w F (Nat.mod i 32) c h
  | 1 => simp only [hd] at h; exact ordRowGet_1_sound τ ha lic w F (Nat.mod i 32) c h
  | 2 => simp only [hd] at h; exact ordRowGet_2_sound τ ha lic w F (Nat.mod i 32) c h
  | 3 => simp only [hd] at h; exact ordRowGet_3_sound τ ha lic w F (Nat.mod i 32) c h
  | 4 => simp only [hd] at h; exact ordRowGet_4_sound τ ha lic w F (Nat.mod i 32) c h
  | 5 => simp only [hd] at h; exact ordRowGet_5_sound τ ha lic w F (Nat.mod i 32) c h
  | 6 => simp only [hd] at h; exact ordRowGet_6_sound τ ha lic w F (Nat.mod i 32) c h
  | 7 => simp only [hd] at h; exact ordRowGet_7_sound τ ha lic w F (Nat.mod i 32) c h
  | 8 => simp only [hd] at h; exact ordRowGet_8_sound τ ha lic w F (Nat.mod i 32) c h
  | 9 => simp only [hd] at h; exact ordRowGet_9_sound τ ha lic w F (Nat.mod i 32) c h
  | 10 => simp only [hd] at h; exact ordRowGet_10_sound τ ha lic w F (Nat.mod i 32) c h
  | 11 => simp only [hd] at h; exact ordRowGet_11_sound τ ha lic w F (Nat.mod i 32) c h
  | 12 => simp only [hd] at h; exact ordRowGet_12_sound τ ha lic w F (Nat.mod i 32) c h
  | 13 => simp only [hd] at h; exact ordRowGet_13_sound τ ha lic w F (Nat.mod i 32) c h
  | 14 => simp only [hd] at h; exact ordRowGet_14_sound τ ha lic w F (Nat.mod i 32) c h
  | 15 => simp only [hd] at h; exact ordRowGet_15_sound τ ha lic w F (Nat.mod i 32) c h
  | 16 => simp only [hd] at h; exact ordRowGet_16_sound τ ha lic w F (Nat.mod i 32) c h
  | 17 => simp only [hd] at h; exact ordRowGet_17_sound τ ha lic w F (Nat.mod i 32) c h
  | 18 => simp only [hd] at h; exact ordRowGet_18_sound τ ha lic w F (Nat.mod i 32) c h
  | 19 => simp only [hd] at h; exact ordRowGet_19_sound τ ha lic w F (Nat.mod i 32) c h
  | 20 => simp only [hd] at h; exact ordRowGet_20_sound τ ha lic w F (Nat.mod i 32) c h
  | 21 => simp only [hd] at h; exact ordRowGet_21_sound τ ha lic w F (Nat.mod i 32) c h
  | 22 => simp only [hd] at h; exact ordRowGet_22_sound τ ha lic w F (Nat.mod i 32) c h
  | 23 => simp only [hd] at h; exact ordRowGet_23_sound τ ha lic w F (Nat.mod i 32) c h
  | 24 => simp only [hd] at h; exact ordRowGet_24_sound τ ha lic w F (Nat.mod i 32) c h
  | 25 => simp only [hd] at h; exact ordRowGet_25_sound τ ha lic w F (Nat.mod i 32) c h
  | 26 => simp only [hd] at h; exact ordRowGet_26_sound τ ha lic w F (Nat.mod i 32) c h
  | 27 => simp only [hd] at h; exact ordRowGet_27_sound τ ha lic w F (Nat.mod i 32) c h
  | 28 => simp only [hd] at h; exact ordRowGet_28_sound τ ha lic w F (Nat.mod i 32) c h
  | 29 => simp only [hd] at h; exact ordRowGet_29_sound τ ha lic w F (Nat.mod i 32) c h
  | 30 => simp only [hd] at h; exact ordRowGet_30_sound τ ha lic w F (Nat.mod i 32) c h
  | 31 => simp only [hd] at h; exact ordRowGet_31_sound τ ha lic w F (Nat.mod i 32) c h
  | 32 => simp only [hd] at h; exact ordRowGet_32_sound τ ha lic w F (Nat.mod i 32) c h
  | 33 => simp only [hd] at h; exact ordRowGet_33_sound τ ha lic w F (Nat.mod i 32) c h
  | _ + 34 => simp only [hd] at h; cases h

public theorem shRowGet_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T) (sym : ∀ c, translate (F c) c = F c)
    (i : Nat) (c : CompiledPN) (h : shRowGet i = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  unfold shRowGet at h
  match hd : Nat.div i 32 with
  | 0 => simp only [hd] at h; exact shRowGet_0_sound τ ha lic w F sym (Nat.mod i 32) c h
  | 1 => simp only [hd] at h; exact shRowGet_1_sound τ ha lic w F sym (Nat.mod i 32) c h
  | 2 => simp only [hd] at h; exact shRowGet_2_sound τ ha lic w F sym (Nat.mod i 32) c h
  | 3 => simp only [hd] at h; exact shRowGet_3_sound τ ha lic w F sym (Nat.mod i 32) c h
  | _ + 4 => simp only [hd] at h; cases h

end MartonPFR.CertInner
