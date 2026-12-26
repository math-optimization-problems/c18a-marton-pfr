module

public import MartonPFR.CertInner.CompiledLib
import MartonPFR.CertInner.ShSources0
import MartonPFR.CertInner.ShSources1
import MartonPFR.CertInner.ShSources2
import MartonPFR.CertInner.ShSources3
import MartonPFR.CertInner.ShSources4
import MartonPFR.CertInner.ShSources5
import MartonPFR.CertInner.ShSources6
import MartonPFR.CertInner.CompiledProof1

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

private theorem shChunk_0_ok : (checkShOpt (shRowGet_0 0) shSrc0 && checkShOpt (shRowGet_0 1) shSrc1 && checkShOpt (shRowGet_0 2) shSrc2 && checkShOpt (shRowGet_0 3) shSrc3 && checkShOpt (shRowGet_0 4) shSrc4 && checkShOpt (shRowGet_0 5) shSrc5 && checkShOpt (shRowGet_0 6) shSrc6 && checkShOpt (shRowGet_0 7) shSrc7 && checkShOpt (shRowGet_0 8) shSrc8 && checkShOpt (shRowGet_0 9) shSrc9 && checkShOpt (shRowGet_0 10) shSrc10 && checkShOpt (shRowGet_0 11) shSrc11 && checkShOpt (shRowGet_0 12) shSrc12 && checkShOpt (shRowGet_0 13) shSrc13 && checkShOpt (shRowGet_0 14) shSrc14 && checkShOpt (shRowGet_0 15) shSrc15 && checkShOpt (shRowGet_0 16) shSrc16 && checkShOpt (shRowGet_0 17) shSrc17 && checkShOpt (shRowGet_0 18) shSrc18 && checkShOpt (shRowGet_0 19) shSrc19 && checkShOpt (shRowGet_0 20) shSrc20 && checkShOpt (shRowGet_0 21) shSrc21 && checkShOpt (shRowGet_0 22) shSrc22 && checkShOpt (shRowGet_0 23) shSrc23 && checkShOpt (shRowGet_0 24) shSrc24 && checkShOpt (shRowGet_0 25) shSrc25 && checkShOpt (shRowGet_0 26) shSrc26 && checkShOpt (shRowGet_0 27) shSrc27 && checkShOpt (shRowGet_0 28) shSrc28 && checkShOpt (shRowGet_0 29) shSrc29 && checkShOpt (shRowGet_0 30) shSrc30 && checkShOpt (shRowGet_0 31) shSrc31) = true := by decide +kernel
public theorem shRowGet_0_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T) (sym : ∀ c, translate (F c) c = F c)
    (off : Nat) (c : CompiledPN) (h : shRowGet_0 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := shChunk_0_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 0) shSrc0 shSrc0_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 1) shSrc1 shSrc1_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 2) shSrc2 shSrc2_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 3) shSrc3 shSrc3_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 4) shSrc4 shSrc4_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 5) shSrc5 shSrc5_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 6) shSrc6 shSrc6_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 7) shSrc7 shSrc7_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 8) shSrc8 shSrc8_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 9) shSrc9 shSrc9_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 10) shSrc10 shSrc10_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 11) shSrc11 shSrc11_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 12) shSrc12 shSrc12_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 13) shSrc13 shSrc13_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 14) shSrc14 shSrc14_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 15) shSrc15 shSrc15_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 16) shSrc16 shSrc16_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 17) shSrc17 shSrc17_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 18) shSrc18 shSrc18_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 19) shSrc19 shSrc19_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 20) shSrc20 shSrc20_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 21) shSrc21 shSrc21_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 22) shSrc22 shSrc22_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 23) shSrc23 shSrc23_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 24) shSrc24 shSrc24_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 25) shSrc25 shSrc25_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 26) shSrc26 shSrc26_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 27) shSrc27 shSrc27_ok hall.1.1.1.1.2 c h
  | 28, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 28) shSrc28 shSrc28_ok hall.1.1.1.2 c h
  | 29, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 29) shSrc29 shSrc29_ok hall.1.1.2 c h
  | 30, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 30) shSrc30 shSrc30_ok hall.1.2 c h
  | 31, h => exact shEntry_sound τ ha lic w F sym (shRowGet_0 31) shSrc31 shSrc31_ok hall.2 c h
  | _ + 32, h => cases h

private theorem shChunk_1_ok : (checkShOpt (shRowGet_1 0) shSrc32 && checkShOpt (shRowGet_1 1) shSrc33 && checkShOpt (shRowGet_1 2) shSrc34 && checkShOpt (shRowGet_1 3) shSrc35 && checkShOpt (shRowGet_1 4) shSrc36 && checkShOpt (shRowGet_1 5) shSrc37 && checkShOpt (shRowGet_1 6) shSrc38 && checkShOpt (shRowGet_1 7) shSrc39 && checkShOpt (shRowGet_1 8) shSrc40 && checkShOpt (shRowGet_1 9) shSrc41 && checkShOpt (shRowGet_1 10) shSrc42 && checkShOpt (shRowGet_1 11) shSrc43 && checkShOpt (shRowGet_1 12) shSrc44 && checkShOpt (shRowGet_1 13) shSrc45 && checkShOpt (shRowGet_1 14) shSrc46 && checkShOpt (shRowGet_1 15) shSrc47 && checkShOpt (shRowGet_1 16) shSrc48 && checkShOpt (shRowGet_1 17) shSrc49 && checkShOpt (shRowGet_1 18) shSrc50 && checkShOpt (shRowGet_1 19) shSrc51 && checkShOpt (shRowGet_1 20) shSrc52 && checkShOpt (shRowGet_1 21) shSrc53 && checkShOpt (shRowGet_1 22) shSrc54 && checkShOpt (shRowGet_1 23) shSrc55 && checkShOpt (shRowGet_1 24) shSrc56 && checkShOpt (shRowGet_1 25) shSrc57 && checkShOpt (shRowGet_1 26) shSrc58 && checkShOpt (shRowGet_1 27) shSrc59 && checkShOpt (shRowGet_1 28) shSrc60 && checkShOpt (shRowGet_1 29) shSrc61 && checkShOpt (shRowGet_1 30) shSrc62 && checkShOpt (shRowGet_1 31) shSrc63) = true := by decide +kernel
public theorem shRowGet_1_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T) (sym : ∀ c, translate (F c) c = F c)
    (off : Nat) (c : CompiledPN) (h : shRowGet_1 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := shChunk_1_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 0) shSrc32 shSrc32_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 1) shSrc33 shSrc33_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 2) shSrc34 shSrc34_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 3) shSrc35 shSrc35_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 4) shSrc36 shSrc36_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 5) shSrc37 shSrc37_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 6) shSrc38 shSrc38_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 7) shSrc39 shSrc39_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 8) shSrc40 shSrc40_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 9) shSrc41 shSrc41_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 10) shSrc42 shSrc42_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 11) shSrc43 shSrc43_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 12) shSrc44 shSrc44_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 13) shSrc45 shSrc45_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 14) shSrc46 shSrc46_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 15) shSrc47 shSrc47_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 16) shSrc48 shSrc48_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 17) shSrc49 shSrc49_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 18) shSrc50 shSrc50_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 19) shSrc51 shSrc51_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 20) shSrc52 shSrc52_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 21) shSrc53 shSrc53_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 22) shSrc54 shSrc54_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 23) shSrc55 shSrc55_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 24) shSrc56 shSrc56_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 25) shSrc57 shSrc57_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 26) shSrc58 shSrc58_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 27) shSrc59 shSrc59_ok hall.1.1.1.1.2 c h
  | 28, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 28) shSrc60 shSrc60_ok hall.1.1.1.2 c h
  | 29, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 29) shSrc61 shSrc61_ok hall.1.1.2 c h
  | 30, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 30) shSrc62 shSrc62_ok hall.1.2 c h
  | 31, h => exact shEntry_sound τ ha lic w F sym (shRowGet_1 31) shSrc63 shSrc63_ok hall.2 c h
  | _ + 32, h => cases h

private theorem shChunk_2_ok : (checkShOpt (shRowGet_2 0) shSrc64 && checkShOpt (shRowGet_2 1) shSrc65 && checkShOpt (shRowGet_2 2) shSrc66 && checkShOpt (shRowGet_2 3) shSrc67 && checkShOpt (shRowGet_2 4) shSrc68 && checkShOpt (shRowGet_2 5) shSrc69 && checkShOpt (shRowGet_2 6) shSrc70 && checkShOpt (shRowGet_2 7) shSrc71 && checkShOpt (shRowGet_2 8) shSrc72 && checkShOpt (shRowGet_2 9) shSrc73 && checkShOpt (shRowGet_2 10) shSrc74 && checkShOpt (shRowGet_2 11) shSrc75 && checkShOpt (shRowGet_2 12) shSrc76 && checkShOpt (shRowGet_2 13) shSrc77 && checkShOpt (shRowGet_2 14) shSrc78 && checkShOpt (shRowGet_2 15) shSrc79 && checkShOpt (shRowGet_2 16) shSrc80 && checkShOpt (shRowGet_2 17) shSrc81 && checkShOpt (shRowGet_2 18) shSrc82 && checkShOpt (shRowGet_2 19) shSrc83 && checkShOpt (shRowGet_2 20) shSrc84 && checkShOpt (shRowGet_2 21) shSrc85 && checkShOpt (shRowGet_2 22) shSrc86 && checkShOpt (shRowGet_2 23) shSrc87 && checkShOpt (shRowGet_2 24) shSrc88 && checkShOpt (shRowGet_2 25) shSrc89 && checkShOpt (shRowGet_2 26) shSrc90 && checkShOpt (shRowGet_2 27) shSrc91 && checkShOpt (shRowGet_2 28) shSrc92 && checkShOpt (shRowGet_2 29) shSrc93 && checkShOpt (shRowGet_2 30) shSrc94 && checkShOpt (shRowGet_2 31) shSrc95) = true := by decide +kernel
public theorem shRowGet_2_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T) (sym : ∀ c, translate (F c) c = F c)
    (off : Nat) (c : CompiledPN) (h : shRowGet_2 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := shChunk_2_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 0) shSrc64 shSrc64_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 1) shSrc65 shSrc65_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 2) shSrc66 shSrc66_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 3) shSrc67 shSrc67_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 4) shSrc68 shSrc68_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 5) shSrc69 shSrc69_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 6) shSrc70 shSrc70_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 7) shSrc71 shSrc71_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 8) shSrc72 shSrc72_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 9) shSrc73 shSrc73_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 10) shSrc74 shSrc74_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 11) shSrc75 shSrc75_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 12) shSrc76 shSrc76_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 13) shSrc77 shSrc77_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 14) shSrc78 shSrc78_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 15) shSrc79 shSrc79_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 16) shSrc80 shSrc80_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 17) shSrc81 shSrc81_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 18) shSrc82 shSrc82_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 19) shSrc83 shSrc83_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 20) shSrc84 shSrc84_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 21) shSrc85 shSrc85_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 22) shSrc86 shSrc86_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 23) shSrc87 shSrc87_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 24) shSrc88 shSrc88_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 25) shSrc89 shSrc89_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 26) shSrc90 shSrc90_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 27) shSrc91 shSrc91_ok hall.1.1.1.1.2 c h
  | 28, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 28) shSrc92 shSrc92_ok hall.1.1.1.2 c h
  | 29, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 29) shSrc93 shSrc93_ok hall.1.1.2 c h
  | 30, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 30) shSrc94 shSrc94_ok hall.1.2 c h
  | 31, h => exact shEntry_sound τ ha lic w F sym (shRowGet_2 31) shSrc95 shSrc95_ok hall.2 c h
  | _ + 32, h => cases h

private theorem shChunk_3_ok : (checkShOpt (shRowGet_3 0) shSrc96 && checkShOpt (shRowGet_3 1) shSrc97) = true := by decide +kernel
public theorem shRowGet_3_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T) (sym : ∀ c, translate (F c) c = F c)
    (off : Nat) (c : CompiledPN) (h : shRowGet_3 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := shChunk_3_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact shEntry_sound τ ha lic w F sym (shRowGet_3 0) shSrc96 shSrc96_ok hall.1 c h
  | 1, h => exact shEntry_sound τ ha lic w F sym (shRowGet_3 1) shSrc97 shSrc97_ok hall.2 c h
  | _ + 2, h => cases h

end MartonPFR.CertInner
