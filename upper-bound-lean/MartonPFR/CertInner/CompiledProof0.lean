module

public import MartonPFR.CertInner.CompiledLib
import MartonPFR.CertInner.OrdSources0
import MartonPFR.CertInner.OrdSources1
import MartonPFR.CertInner.OrdSources10
import MartonPFR.CertInner.OrdSources11
import MartonPFR.CertInner.OrdSources12
import MartonPFR.CertInner.OrdSources13
import MartonPFR.CertInner.OrdSources14
import MartonPFR.CertInner.OrdSources15
import MartonPFR.CertInner.OrdSources16
import MartonPFR.CertInner.OrdSources17
import MartonPFR.CertInner.OrdSources18
import MartonPFR.CertInner.OrdSources19
import MartonPFR.CertInner.OrdSources2
import MartonPFR.CertInner.OrdSources20
import MartonPFR.CertInner.OrdSources21
import MartonPFR.CertInner.OrdSources22
import MartonPFR.CertInner.OrdSources3
import MartonPFR.CertInner.OrdSources4
import MartonPFR.CertInner.OrdSources5
import MartonPFR.CertInner.OrdSources6
import MartonPFR.CertInner.OrdSources7
import MartonPFR.CertInner.OrdSources8
import MartonPFR.CertInner.OrdSources9
import MartonPFR.CertKL.Step2

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

private theorem ordChunk_0_ok : (checkOrdOpt (ordRowGet_0 0) ordSrc0 && checkOrdOpt (ordRowGet_0 1) ordSrc1 && checkOrdOpt (ordRowGet_0 2) ordSrc2 && checkOrdOpt (ordRowGet_0 3) ordSrc3 && checkOrdOpt (ordRowGet_0 4) ordSrc4 && checkOrdOpt (ordRowGet_0 5) ordSrc5 && checkOrdOpt (ordRowGet_0 6) ordSrc6 && checkOrdOpt (ordRowGet_0 7) ordSrc7 && checkOrdOpt (ordRowGet_0 8) ordSrc8 && checkOrdOpt (ordRowGet_0 9) ordSrc9 && checkOrdOpt (ordRowGet_0 10) ordSrc10 && checkOrdOpt (ordRowGet_0 11) ordSrc11 && checkOrdOpt (ordRowGet_0 12) ordSrc12 && checkOrdOpt (ordRowGet_0 13) ordSrc13 && checkOrdOpt (ordRowGet_0 14) ordSrc14 && checkOrdOpt (ordRowGet_0 15) ordSrc15 && checkOrdOpt (ordRowGet_0 16) ordSrc16 && checkOrdOpt (ordRowGet_0 17) ordSrc17 && checkOrdOpt (ordRowGet_0 18) ordSrc18 && checkOrdOpt (ordRowGet_0 19) ordSrc19 && checkOrdOpt (ordRowGet_0 20) ordSrc20 && checkOrdOpt (ordRowGet_0 21) ordSrc21 && checkOrdOpt (ordRowGet_0 22) ordSrc22 && checkOrdOpt (ordRowGet_0 23) ordSrc23 && checkOrdOpt (ordRowGet_0 24) ordSrc24 && checkOrdOpt (ordRowGet_0 25) ordSrc25 && checkOrdOpt (ordRowGet_0 26) ordSrc26 && checkOrdOpt (ordRowGet_0 27) ordSrc27 && checkOrdOpt (ordRowGet_0 28) ordSrc28 && checkOrdOpt (ordRowGet_0 29) ordSrc29 && checkOrdOpt (ordRowGet_0 30) ordSrc30 && checkOrdOpt (ordRowGet_0 31) ordSrc31) = true := by decide +kernel
public theorem ordRowGet_0_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_0 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_0_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 0) ordSrc0 ordSrc0_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 1) ordSrc1 ordSrc1_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 2) ordSrc2 ordSrc2_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 3) ordSrc3 ordSrc3_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 4) ordSrc4 ordSrc4_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 5) ordSrc5 ordSrc5_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 6) ordSrc6 ordSrc6_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 7) ordSrc7 ordSrc7_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 8) ordSrc8 ordSrc8_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 9) ordSrc9 ordSrc9_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 10) ordSrc10 ordSrc10_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 11) ordSrc11 ordSrc11_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 12) ordSrc12 ordSrc12_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 13) ordSrc13 ordSrc13_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 14) ordSrc14 ordSrc14_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 15) ordSrc15 ordSrc15_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 16) ordSrc16 ordSrc16_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 17) ordSrc17 ordSrc17_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 18) ordSrc18 ordSrc18_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 19) ordSrc19 ordSrc19_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 20) ordSrc20 ordSrc20_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 21) ordSrc21 ordSrc21_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 22) ordSrc22 ordSrc22_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 23) ordSrc23 ordSrc23_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 24) ordSrc24 ordSrc24_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 25) ordSrc25 ordSrc25_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 26) ordSrc26 ordSrc26_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 27) ordSrc27 ordSrc27_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 28) ordSrc28 ordSrc28_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 29) ordSrc29 ordSrc29_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 30) ordSrc30 ordSrc30_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_0 31) ordSrc31 ordSrc31_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_1_ok : (checkOrdOpt (ordRowGet_1 0) ordSrc32 && checkOrdOpt (ordRowGet_1 1) ordSrc33 && checkOrdOpt (ordRowGet_1 2) ordSrc34 && checkOrdOpt (ordRowGet_1 3) ordSrc35 && checkOrdOpt (ordRowGet_1 4) ordSrc36 && checkOrdOpt (ordRowGet_1 5) ordSrc37 && checkOrdOpt (ordRowGet_1 6) ordSrc38 && checkOrdOpt (ordRowGet_1 7) ordSrc39 && checkOrdOpt (ordRowGet_1 8) ordSrc40 && checkOrdOpt (ordRowGet_1 9) ordSrc41 && checkOrdOpt (ordRowGet_1 10) ordSrc42 && checkOrdOpt (ordRowGet_1 11) ordSrc43 && checkOrdOpt (ordRowGet_1 12) ordSrc44 && checkOrdOpt (ordRowGet_1 13) ordSrc45 && checkOrdOpt (ordRowGet_1 14) ordSrc46 && checkOrdOpt (ordRowGet_1 15) ordSrc47 && checkOrdOpt (ordRowGet_1 16) ordSrc48 && checkOrdOpt (ordRowGet_1 17) ordSrc49 && checkOrdOpt (ordRowGet_1 18) ordSrc50 && checkOrdOpt (ordRowGet_1 19) ordSrc51 && checkOrdOpt (ordRowGet_1 20) ordSrc52 && checkOrdOpt (ordRowGet_1 21) ordSrc53 && checkOrdOpt (ordRowGet_1 22) ordSrc54 && checkOrdOpt (ordRowGet_1 23) ordSrc55 && checkOrdOpt (ordRowGet_1 24) ordSrc56 && checkOrdOpt (ordRowGet_1 25) ordSrc57 && checkOrdOpt (ordRowGet_1 26) ordSrc58 && checkOrdOpt (ordRowGet_1 27) ordSrc59 && checkOrdOpt (ordRowGet_1 28) ordSrc60 && checkOrdOpt (ordRowGet_1 29) ordSrc61 && checkOrdOpt (ordRowGet_1 30) ordSrc62 && checkOrdOpt (ordRowGet_1 31) ordSrc63) = true := by decide +kernel
public theorem ordRowGet_1_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_1 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_1_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 0) ordSrc32 ordSrc32_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 1) ordSrc33 ordSrc33_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 2) ordSrc34 ordSrc34_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 3) ordSrc35 ordSrc35_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 4) ordSrc36 ordSrc36_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 5) ordSrc37 ordSrc37_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 6) ordSrc38 ordSrc38_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 7) ordSrc39 ordSrc39_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 8) ordSrc40 ordSrc40_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 9) ordSrc41 ordSrc41_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 10) ordSrc42 ordSrc42_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 11) ordSrc43 ordSrc43_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 12) ordSrc44 ordSrc44_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 13) ordSrc45 ordSrc45_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 14) ordSrc46 ordSrc46_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 15) ordSrc47 ordSrc47_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 16) ordSrc48 ordSrc48_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 17) ordSrc49 ordSrc49_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 18) ordSrc50 ordSrc50_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 19) ordSrc51 ordSrc51_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 20) ordSrc52 ordSrc52_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 21) ordSrc53 ordSrc53_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 22) ordSrc54 ordSrc54_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 23) ordSrc55 ordSrc55_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 24) ordSrc56 ordSrc56_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 25) ordSrc57 ordSrc57_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 26) ordSrc58 ordSrc58_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 27) ordSrc59 ordSrc59_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 28) ordSrc60 ordSrc60_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 29) ordSrc61 ordSrc61_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 30) ordSrc62 ordSrc62_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_1 31) ordSrc63 ordSrc63_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_2_ok : (checkOrdOpt (ordRowGet_2 0) ordSrc64 && checkOrdOpt (ordRowGet_2 1) ordSrc65 && checkOrdOpt (ordRowGet_2 2) ordSrc66 && checkOrdOpt (ordRowGet_2 3) ordSrc67 && checkOrdOpt (ordRowGet_2 4) ordSrc68 && checkOrdOpt (ordRowGet_2 5) ordSrc69 && checkOrdOpt (ordRowGet_2 6) ordSrc70 && checkOrdOpt (ordRowGet_2 7) ordSrc71 && checkOrdOpt (ordRowGet_2 8) ordSrc72 && checkOrdOpt (ordRowGet_2 9) ordSrc73 && checkOrdOpt (ordRowGet_2 10) ordSrc74 && checkOrdOpt (ordRowGet_2 11) ordSrc75 && checkOrdOpt (ordRowGet_2 12) ordSrc76 && checkOrdOpt (ordRowGet_2 13) ordSrc77 && checkOrdOpt (ordRowGet_2 14) ordSrc78 && checkOrdOpt (ordRowGet_2 15) ordSrc79 && checkOrdOpt (ordRowGet_2 16) ordSrc80 && checkOrdOpt (ordRowGet_2 17) ordSrc81 && checkOrdOpt (ordRowGet_2 18) ordSrc82 && checkOrdOpt (ordRowGet_2 19) ordSrc83 && checkOrdOpt (ordRowGet_2 20) ordSrc84 && checkOrdOpt (ordRowGet_2 21) ordSrc85 && checkOrdOpt (ordRowGet_2 22) ordSrc86 && checkOrdOpt (ordRowGet_2 23) ordSrc87 && checkOrdOpt (ordRowGet_2 24) ordSrc88 && checkOrdOpt (ordRowGet_2 25) ordSrc89 && checkOrdOpt (ordRowGet_2 26) ordSrc90 && checkOrdOpt (ordRowGet_2 27) ordSrc91 && checkOrdOpt (ordRowGet_2 28) ordSrc92 && checkOrdOpt (ordRowGet_2 29) ordSrc93 && checkOrdOpt (ordRowGet_2 30) ordSrc94 && checkOrdOpt (ordRowGet_2 31) ordSrc95) = true := by decide +kernel
public theorem ordRowGet_2_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_2 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_2_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 0) ordSrc64 ordSrc64_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 1) ordSrc65 ordSrc65_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 2) ordSrc66 ordSrc66_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 3) ordSrc67 ordSrc67_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 4) ordSrc68 ordSrc68_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 5) ordSrc69 ordSrc69_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 6) ordSrc70 ordSrc70_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 7) ordSrc71 ordSrc71_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 8) ordSrc72 ordSrc72_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 9) ordSrc73 ordSrc73_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 10) ordSrc74 ordSrc74_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 11) ordSrc75 ordSrc75_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 12) ordSrc76 ordSrc76_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 13) ordSrc77 ordSrc77_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 14) ordSrc78 ordSrc78_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 15) ordSrc79 ordSrc79_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 16) ordSrc80 ordSrc80_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 17) ordSrc81 ordSrc81_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 18) ordSrc82 ordSrc82_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 19) ordSrc83 ordSrc83_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 20) ordSrc84 ordSrc84_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 21) ordSrc85 ordSrc85_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 22) ordSrc86 ordSrc86_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 23) ordSrc87 ordSrc87_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 24) ordSrc88 ordSrc88_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 25) ordSrc89 ordSrc89_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 26) ordSrc90 ordSrc90_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 27) ordSrc91 ordSrc91_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 28) ordSrc92 ordSrc92_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 29) ordSrc93 ordSrc93_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 30) ordSrc94 ordSrc94_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_2 31) ordSrc95 ordSrc95_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_3_ok : (checkOrdOpt (ordRowGet_3 0) ordSrc96 && checkOrdOpt (ordRowGet_3 1) ordSrc97 && checkOrdOpt (ordRowGet_3 2) ordSrc98 && checkOrdOpt (ordRowGet_3 3) ordSrc99 && checkOrdOpt (ordRowGet_3 4) ordSrc100 && checkOrdOpt (ordRowGet_3 5) ordSrc101 && checkOrdOpt (ordRowGet_3 6) ordSrc102 && checkOrdOpt (ordRowGet_3 7) ordSrc103 && checkOrdOpt (ordRowGet_3 8) ordSrc104 && checkOrdOpt (ordRowGet_3 9) ordSrc105 && checkOrdOpt (ordRowGet_3 10) ordSrc106 && checkOrdOpt (ordRowGet_3 11) ordSrc107 && checkOrdOpt (ordRowGet_3 12) ordSrc108 && checkOrdOpt (ordRowGet_3 13) ordSrc109 && checkOrdOpt (ordRowGet_3 14) ordSrc110 && checkOrdOpt (ordRowGet_3 15) ordSrc111 && checkOrdOpt (ordRowGet_3 16) ordSrc112 && checkOrdOpt (ordRowGet_3 17) ordSrc113 && checkOrdOpt (ordRowGet_3 18) ordSrc114 && checkOrdOpt (ordRowGet_3 19) ordSrc115 && checkOrdOpt (ordRowGet_3 20) ordSrc116 && checkOrdOpt (ordRowGet_3 21) ordSrc117 && checkOrdOpt (ordRowGet_3 22) ordSrc118 && checkOrdOpt (ordRowGet_3 23) ordSrc119 && checkOrdOpt (ordRowGet_3 24) ordSrc120 && checkOrdOpt (ordRowGet_3 25) ordSrc121 && checkOrdOpt (ordRowGet_3 26) ordSrc122 && checkOrdOpt (ordRowGet_3 27) ordSrc123 && checkOrdOpt (ordRowGet_3 28) ordSrc124 && checkOrdOpt (ordRowGet_3 29) ordSrc125 && checkOrdOpt (ordRowGet_3 30) ordSrc126 && checkOrdOpt (ordRowGet_3 31) ordSrc127) = true := by decide +kernel
public theorem ordRowGet_3_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_3 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_3_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 0) ordSrc96 ordSrc96_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 1) ordSrc97 ordSrc97_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 2) ordSrc98 ordSrc98_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 3) ordSrc99 ordSrc99_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 4) ordSrc100 ordSrc100_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 5) ordSrc101 ordSrc101_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 6) ordSrc102 ordSrc102_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 7) ordSrc103 ordSrc103_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 8) ordSrc104 ordSrc104_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 9) ordSrc105 ordSrc105_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 10) ordSrc106 ordSrc106_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 11) ordSrc107 ordSrc107_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 12) ordSrc108 ordSrc108_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 13) ordSrc109 ordSrc109_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 14) ordSrc110 ordSrc110_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 15) ordSrc111 ordSrc111_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 16) ordSrc112 ordSrc112_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 17) ordSrc113 ordSrc113_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 18) ordSrc114 ordSrc114_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 19) ordSrc115 ordSrc115_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 20) ordSrc116 ordSrc116_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 21) ordSrc117 ordSrc117_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 22) ordSrc118 ordSrc118_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 23) ordSrc119 ordSrc119_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 24) ordSrc120 ordSrc120_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 25) ordSrc121 ordSrc121_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 26) ordSrc122 ordSrc122_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 27) ordSrc123 ordSrc123_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 28) ordSrc124 ordSrc124_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 29) ordSrc125 ordSrc125_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 30) ordSrc126 ordSrc126_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_3 31) ordSrc127 ordSrc127_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_4_ok : (checkOrdOpt (ordRowGet_4 0) ordSrc128 && checkOrdOpt (ordRowGet_4 1) ordSrc129 && checkOrdOpt (ordRowGet_4 2) ordSrc130 && checkOrdOpt (ordRowGet_4 3) ordSrc131 && checkOrdOpt (ordRowGet_4 4) ordSrc132 && checkOrdOpt (ordRowGet_4 5) ordSrc133 && checkOrdOpt (ordRowGet_4 6) ordSrc134 && checkOrdOpt (ordRowGet_4 7) ordSrc135 && checkOrdOpt (ordRowGet_4 8) ordSrc136 && checkOrdOpt (ordRowGet_4 9) ordSrc137 && checkOrdOpt (ordRowGet_4 10) ordSrc138 && checkOrdOpt (ordRowGet_4 11) ordSrc139 && checkOrdOpt (ordRowGet_4 12) ordSrc140 && checkOrdOpt (ordRowGet_4 13) ordSrc141 && checkOrdOpt (ordRowGet_4 14) ordSrc142 && checkOrdOpt (ordRowGet_4 15) ordSrc143 && checkOrdOpt (ordRowGet_4 16) ordSrc144 && checkOrdOpt (ordRowGet_4 17) ordSrc145 && checkOrdOpt (ordRowGet_4 18) ordSrc146 && checkOrdOpt (ordRowGet_4 19) ordSrc147 && checkOrdOpt (ordRowGet_4 20) ordSrc148 && checkOrdOpt (ordRowGet_4 21) ordSrc149 && checkOrdOpt (ordRowGet_4 22) ordSrc150 && checkOrdOpt (ordRowGet_4 23) ordSrc151 && checkOrdOpt (ordRowGet_4 24) ordSrc152 && checkOrdOpt (ordRowGet_4 25) ordSrc153 && checkOrdOpt (ordRowGet_4 26) ordSrc154 && checkOrdOpt (ordRowGet_4 27) ordSrc155 && checkOrdOpt (ordRowGet_4 28) ordSrc156 && checkOrdOpt (ordRowGet_4 29) ordSrc157 && checkOrdOpt (ordRowGet_4 30) ordSrc158 && checkOrdOpt (ordRowGet_4 31) ordSrc159) = true := by decide +kernel
public theorem ordRowGet_4_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_4 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_4_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 0) ordSrc128 ordSrc128_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 1) ordSrc129 ordSrc129_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 2) ordSrc130 ordSrc130_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 3) ordSrc131 ordSrc131_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 4) ordSrc132 ordSrc132_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 5) ordSrc133 ordSrc133_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 6) ordSrc134 ordSrc134_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 7) ordSrc135 ordSrc135_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 8) ordSrc136 ordSrc136_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 9) ordSrc137 ordSrc137_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 10) ordSrc138 ordSrc138_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 11) ordSrc139 ordSrc139_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 12) ordSrc140 ordSrc140_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 13) ordSrc141 ordSrc141_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 14) ordSrc142 ordSrc142_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 15) ordSrc143 ordSrc143_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 16) ordSrc144 ordSrc144_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 17) ordSrc145 ordSrc145_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 18) ordSrc146 ordSrc146_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 19) ordSrc147 ordSrc147_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 20) ordSrc148 ordSrc148_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 21) ordSrc149 ordSrc149_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 22) ordSrc150 ordSrc150_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 23) ordSrc151 ordSrc151_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 24) ordSrc152 ordSrc152_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 25) ordSrc153 ordSrc153_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 26) ordSrc154 ordSrc154_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 27) ordSrc155 ordSrc155_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 28) ordSrc156 ordSrc156_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 29) ordSrc157 ordSrc157_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 30) ordSrc158 ordSrc158_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_4 31) ordSrc159 ordSrc159_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_5_ok : (checkOrdOpt (ordRowGet_5 0) ordSrc160 && checkOrdOpt (ordRowGet_5 1) ordSrc161 && checkOrdOpt (ordRowGet_5 2) ordSrc162 && checkOrdOpt (ordRowGet_5 3) ordSrc163 && checkOrdOpt (ordRowGet_5 4) ordSrc164 && checkOrdOpt (ordRowGet_5 5) ordSrc165 && checkOrdOpt (ordRowGet_5 6) ordSrc166 && checkOrdOpt (ordRowGet_5 7) ordSrc167 && checkOrdOpt (ordRowGet_5 8) ordSrc168 && checkOrdOpt (ordRowGet_5 9) ordSrc169 && checkOrdOpt (ordRowGet_5 10) ordSrc170 && checkOrdOpt (ordRowGet_5 11) ordSrc171 && checkOrdOpt (ordRowGet_5 12) ordSrc172 && checkOrdOpt (ordRowGet_5 13) ordSrc173 && checkOrdOpt (ordRowGet_5 14) ordSrc174 && checkOrdOpt (ordRowGet_5 15) ordSrc175 && checkOrdOpt (ordRowGet_5 16) ordSrc176 && checkOrdOpt (ordRowGet_5 17) ordSrc177 && checkOrdOpt (ordRowGet_5 18) ordSrc178 && checkOrdOpt (ordRowGet_5 19) ordSrc179 && checkOrdOpt (ordRowGet_5 20) ordSrc180 && checkOrdOpt (ordRowGet_5 21) ordSrc181 && checkOrdOpt (ordRowGet_5 22) ordSrc182 && checkOrdOpt (ordRowGet_5 23) ordSrc183 && checkOrdOpt (ordRowGet_5 24) ordSrc184 && checkOrdOpt (ordRowGet_5 25) ordSrc185 && checkOrdOpt (ordRowGet_5 26) ordSrc186 && checkOrdOpt (ordRowGet_5 27) ordSrc187 && checkOrdOpt (ordRowGet_5 28) ordSrc188 && checkOrdOpt (ordRowGet_5 29) ordSrc189 && checkOrdOpt (ordRowGet_5 30) ordSrc190 && checkOrdOpt (ordRowGet_5 31) ordSrc191) = true := by decide +kernel
public theorem ordRowGet_5_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_5 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_5_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 0) ordSrc160 ordSrc160_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 1) ordSrc161 ordSrc161_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 2) ordSrc162 ordSrc162_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 3) ordSrc163 ordSrc163_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 4) ordSrc164 ordSrc164_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 5) ordSrc165 ordSrc165_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 6) ordSrc166 ordSrc166_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 7) ordSrc167 ordSrc167_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 8) ordSrc168 ordSrc168_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 9) ordSrc169 ordSrc169_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 10) ordSrc170 ordSrc170_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 11) ordSrc171 ordSrc171_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 12) ordSrc172 ordSrc172_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 13) ordSrc173 ordSrc173_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 14) ordSrc174 ordSrc174_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 15) ordSrc175 ordSrc175_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 16) ordSrc176 ordSrc176_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 17) ordSrc177 ordSrc177_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 18) ordSrc178 ordSrc178_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 19) ordSrc179 ordSrc179_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 20) ordSrc180 ordSrc180_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 21) ordSrc181 ordSrc181_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 22) ordSrc182 ordSrc182_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 23) ordSrc183 ordSrc183_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 24) ordSrc184 ordSrc184_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 25) ordSrc185 ordSrc185_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 26) ordSrc186 ordSrc186_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 27) ordSrc187 ordSrc187_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 28) ordSrc188 ordSrc188_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 29) ordSrc189 ordSrc189_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 30) ordSrc190 ordSrc190_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_5 31) ordSrc191 ordSrc191_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_6_ok : (checkOrdOpt (ordRowGet_6 0) ordSrc192 && checkOrdOpt (ordRowGet_6 1) ordSrc193 && checkOrdOpt (ordRowGet_6 2) ordSrc194 && checkOrdOpt (ordRowGet_6 3) ordSrc195 && checkOrdOpt (ordRowGet_6 4) ordSrc196 && checkOrdOpt (ordRowGet_6 5) ordSrc197 && checkOrdOpt (ordRowGet_6 6) ordSrc198 && checkOrdOpt (ordRowGet_6 7) ordSrc199 && checkOrdOpt (ordRowGet_6 8) ordSrc200 && checkOrdOpt (ordRowGet_6 9) ordSrc201 && checkOrdOpt (ordRowGet_6 10) ordSrc202 && checkOrdOpt (ordRowGet_6 11) ordSrc203 && checkOrdOpt (ordRowGet_6 12) ordSrc204 && checkOrdOpt (ordRowGet_6 13) ordSrc205 && checkOrdOpt (ordRowGet_6 14) ordSrc206 && checkOrdOpt (ordRowGet_6 15) ordSrc207 && checkOrdOpt (ordRowGet_6 16) ordSrc208 && checkOrdOpt (ordRowGet_6 17) ordSrc209 && checkOrdOpt (ordRowGet_6 18) ordSrc210 && checkOrdOpt (ordRowGet_6 19) ordSrc211 && checkOrdOpt (ordRowGet_6 20) ordSrc212 && checkOrdOpt (ordRowGet_6 21) ordSrc213 && checkOrdOpt (ordRowGet_6 22) ordSrc214 && checkOrdOpt (ordRowGet_6 23) ordSrc215 && checkOrdOpt (ordRowGet_6 24) ordSrc216 && checkOrdOpt (ordRowGet_6 25) ordSrc217 && checkOrdOpt (ordRowGet_6 26) ordSrc218 && checkOrdOpt (ordRowGet_6 27) ordSrc219 && checkOrdOpt (ordRowGet_6 28) ordSrc220 && checkOrdOpt (ordRowGet_6 29) ordSrc221 && checkOrdOpt (ordRowGet_6 30) ordSrc222 && checkOrdOpt (ordRowGet_6 31) ordSrc223) = true := by decide +kernel
public theorem ordRowGet_6_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_6 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_6_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 0) ordSrc192 ordSrc192_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 1) ordSrc193 ordSrc193_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 2) ordSrc194 ordSrc194_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 3) ordSrc195 ordSrc195_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 4) ordSrc196 ordSrc196_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 5) ordSrc197 ordSrc197_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 6) ordSrc198 ordSrc198_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 7) ordSrc199 ordSrc199_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 8) ordSrc200 ordSrc200_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 9) ordSrc201 ordSrc201_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 10) ordSrc202 ordSrc202_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 11) ordSrc203 ordSrc203_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 12) ordSrc204 ordSrc204_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 13) ordSrc205 ordSrc205_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 14) ordSrc206 ordSrc206_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 15) ordSrc207 ordSrc207_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 16) ordSrc208 ordSrc208_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 17) ordSrc209 ordSrc209_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 18) ordSrc210 ordSrc210_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 19) ordSrc211 ordSrc211_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 20) ordSrc212 ordSrc212_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 21) ordSrc213 ordSrc213_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 22) ordSrc214 ordSrc214_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 23) ordSrc215 ordSrc215_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 24) ordSrc216 ordSrc216_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 25) ordSrc217 ordSrc217_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 26) ordSrc218 ordSrc218_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 27) ordSrc219 ordSrc219_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 28) ordSrc220 ordSrc220_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 29) ordSrc221 ordSrc221_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 30) ordSrc222 ordSrc222_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_6 31) ordSrc223 ordSrc223_ok hall.2 c h
  | _ + 32, h => cases h

end MartonPFR.CertInner
