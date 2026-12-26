module

public import MartonPFR.CertInner.CompiledLib
import MartonPFR.CertInner.OrdSources22
import MartonPFR.CertInner.OrdSources23
import MartonPFR.CertInner.OrdSources24
import MartonPFR.CertInner.OrdSources25
import MartonPFR.CertInner.OrdSources26
import MartonPFR.CertInner.OrdSources27
import MartonPFR.CertInner.OrdSources28
import MartonPFR.CertInner.OrdSources29
import MartonPFR.CertInner.OrdSources30
import MartonPFR.CertInner.OrdSources31
import MartonPFR.CertInner.OrdSources32
import MartonPFR.CertInner.OrdSources33
import MartonPFR.CertInner.OrdSources34
import MartonPFR.CertInner.OrdSources35
import MartonPFR.CertInner.OrdSources36
import MartonPFR.CertInner.OrdSources37
import MartonPFR.CertInner.OrdSources38p1
import MartonPFR.CertInner.OrdSources38p2
import MartonPFR.CertInner.OrdSources38p3
import MartonPFR.CertInner.OrdSources38p4
import MartonPFR.CertInner.OrdSources38p5
import MartonPFR.CertInner.OrdSources38p6
import MartonPFR.CertInner.OrdSources38p7
import MartonPFR.CertInner.OrdSources38p8
import MartonPFR.CertInner.OrdSources38p9
import MartonPFR.CertInner.OrdSources38s
import MartonPFR.CertInner.OrdSources39p0
import MartonPFR.CertInner.OrdSources39p1
import MartonPFR.CertInner.OrdSources39p2
import MartonPFR.CertInner.OrdSources39p3
import MartonPFR.CertInner.OrdSources39p6
import MartonPFR.CertInner.OrdSources39p7
import MartonPFR.CertInner.OrdSources39p8
import MartonPFR.CertInner.OrdSources39p9
import MartonPFR.CertInner.OrdSources39s
import MartonPFR.CertInner.OrdSources40p0
import MartonPFR.CertInner.OrdSources40p3
import MartonPFR.CertInner.OrdSources40p7
import MartonPFR.CertInner.OrdSources40p8
import MartonPFR.CertInner.OrdSources40p9
import MartonPFR.CertInner.OrdSources40s
import MartonPFR.CertInner.OrdSources41p1
import MartonPFR.CertInner.OrdSources41p6
import MartonPFR.CertInner.OrdSources41p8
import MartonPFR.CertInner.OrdSources41s
import MartonPFR.CertInner.OrdSources42p1
import MartonPFR.CertInner.OrdSources42p2
import MartonPFR.CertInner.OrdSources42p3
import MartonPFR.CertInner.OrdSources42p4
import MartonPFR.CertInner.OrdSources42p6
import MartonPFR.CertInner.OrdSources42p7
import MartonPFR.CertInner.OrdSources42p8
import MartonPFR.CertInner.OrdSources42s
import MartonPFR.CertInner.OrdSources43p0
import MartonPFR.CertInner.OrdSources43p1
import MartonPFR.CertInner.OrdSources43p2
import MartonPFR.CertInner.OrdSources43p3
import MartonPFR.CertInner.OrdSources43p4
import MartonPFR.CertInner.OrdSources43p5
import MartonPFR.CertInner.OrdSources43p6
import MartonPFR.CertInner.OrdSources43p7
import MartonPFR.CertInner.OrdSources43p8
import MartonPFR.CertInner.OrdSources43p9
import MartonPFR.CertInner.OrdSources44p0
import MartonPFR.CertInner.OrdSources44p1
import MartonPFR.CertInner.OrdSources44p2
import MartonPFR.CertInner.OrdSources44p4
import MartonPFR.CertInner.OrdSources44p5
import MartonPFR.CertInner.OrdSources44p6
import MartonPFR.CertInner.OrdSources44p7
import MartonPFR.CertInner.OrdSources44s
import MartonPFR.CertKL.Step3

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

private theorem ordChunk_7_ok : (checkOrdOpt (ordRowGet_7 0) ordSrc224 && checkOrdOpt (ordRowGet_7 1) ordSrc225 && checkOrdOpt (ordRowGet_7 2) ordSrc226 && checkOrdOpt (ordRowGet_7 3) ordSrc227 && checkOrdOpt (ordRowGet_7 4) ordSrc228 && checkOrdOpt (ordRowGet_7 5) ordSrc229 && checkOrdOpt (ordRowGet_7 6) ordSrc230 && checkOrdOpt (ordRowGet_7 7) ordSrc231 && checkOrdOpt (ordRowGet_7 8) ordSrc232 && checkOrdOpt (ordRowGet_7 9) ordSrc233 && checkOrdOpt (ordRowGet_7 10) ordSrc234 && checkOrdOpt (ordRowGet_7 11) ordSrc235 && checkOrdOpt (ordRowGet_7 12) ordSrc236 && checkOrdOpt (ordRowGet_7 13) ordSrc237 && checkOrdOpt (ordRowGet_7 14) ordSrc238 && checkOrdOpt (ordRowGet_7 15) ordSrc239 && checkOrdOpt (ordRowGet_7 16) ordSrc240 && checkOrdOpt (ordRowGet_7 17) ordSrc241 && checkOrdOpt (ordRowGet_7 18) ordSrc242 && checkOrdOpt (ordRowGet_7 19) ordSrc243 && checkOrdOpt (ordRowGet_7 20) ordSrc244 && checkOrdOpt (ordRowGet_7 21) ordSrc245 && checkOrdOpt (ordRowGet_7 22) ordSrc246 && checkOrdOpt (ordRowGet_7 23) ordSrc247 && checkOrdOpt (ordRowGet_7 24) ordSrc248 && checkOrdOpt (ordRowGet_7 25) ordSrc249 && checkOrdOpt (ordRowGet_7 26) ordSrc250 && checkOrdOpt (ordRowGet_7 27) ordSrc251 && checkOrdOpt (ordRowGet_7 28) ordSrc252 && checkOrdOpt (ordRowGet_7 29) ordSrc253 && checkOrdOpt (ordRowGet_7 30) ordSrc254 && checkOrdOpt (ordRowGet_7 31) ordSrc255) = true := by decide +kernel
public theorem ordRowGet_7_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_7 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_7_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 0) ordSrc224 ordSrc224_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 1) ordSrc225 ordSrc225_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 2) ordSrc226 ordSrc226_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 3) ordSrc227 ordSrc227_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 4) ordSrc228 ordSrc228_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 5) ordSrc229 ordSrc229_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 6) ordSrc230 ordSrc230_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 7) ordSrc231 ordSrc231_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 8) ordSrc232 ordSrc232_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 9) ordSrc233 ordSrc233_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 10) ordSrc234 ordSrc234_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 11) ordSrc235 ordSrc235_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 12) ordSrc236 ordSrc236_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 13) ordSrc237 ordSrc237_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 14) ordSrc238 ordSrc238_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 15) ordSrc239 ordSrc239_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 16) ordSrc240 ordSrc240_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 17) ordSrc241 ordSrc241_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 18) ordSrc242 ordSrc242_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 19) ordSrc243 ordSrc243_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 20) ordSrc244 ordSrc244_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 21) ordSrc245 ordSrc245_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 22) ordSrc246 ordSrc246_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 23) ordSrc247 ordSrc247_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 24) ordSrc248 ordSrc248_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 25) ordSrc249 ordSrc249_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 26) ordSrc250 ordSrc250_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 27) ordSrc251 ordSrc251_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 28) ordSrc252 ordSrc252_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 29) ordSrc253 ordSrc253_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 30) ordSrc254 ordSrc254_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_7 31) ordSrc255 ordSrc255_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_8_ok : (checkOrdOpt (ordRowGet_8 0) ordSrc256 && checkOrdOpt (ordRowGet_8 1) ordSrc257 && checkOrdOpt (ordRowGet_8 2) ordSrc258 && checkOrdOpt (ordRowGet_8 3) ordSrc259 && checkOrdOpt (ordRowGet_8 4) ordSrc260 && checkOrdOpt (ordRowGet_8 5) ordSrc261 && checkOrdOpt (ordRowGet_8 6) ordSrc262 && checkOrdOpt (ordRowGet_8 7) ordSrc263 && checkOrdOpt (ordRowGet_8 8) ordSrc264 && checkOrdOpt (ordRowGet_8 9) ordSrc265 && checkOrdOpt (ordRowGet_8 10) ordSrc266 && checkOrdOpt (ordRowGet_8 11) ordSrc267 && checkOrdOpt (ordRowGet_8 12) ordSrc268 && checkOrdOpt (ordRowGet_8 13) ordSrc269 && checkOrdOpt (ordRowGet_8 14) ordSrc270 && checkOrdOpt (ordRowGet_8 15) ordSrc271 && checkOrdOpt (ordRowGet_8 16) ordSrc272 && checkOrdOpt (ordRowGet_8 17) ordSrc273 && checkOrdOpt (ordRowGet_8 18) ordSrc274 && checkOrdOpt (ordRowGet_8 19) ordSrc275 && checkOrdOpt (ordRowGet_8 20) ordSrc276 && checkOrdOpt (ordRowGet_8 21) ordSrc277 && checkOrdOpt (ordRowGet_8 22) ordSrc278 && checkOrdOpt (ordRowGet_8 23) ordSrc279 && checkOrdOpt (ordRowGet_8 24) ordSrc280 && checkOrdOpt (ordRowGet_8 25) ordSrc281 && checkOrdOpt (ordRowGet_8 26) ordSrc282 && checkOrdOpt (ordRowGet_8 27) ordSrc283 && checkOrdOpt (ordRowGet_8 28) ordSrc284 && checkOrdOpt (ordRowGet_8 29) ordSrc285 && checkOrdOpt (ordRowGet_8 30) ordSrc286 && checkOrdOpt (ordRowGet_8 31) ordSrc287) = true := by decide +kernel
public theorem ordRowGet_8_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_8 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_8_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 0) ordSrc256 ordSrc256_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 1) ordSrc257 ordSrc257_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 2) ordSrc258 ordSrc258_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 3) ordSrc259 ordSrc259_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 4) ordSrc260 ordSrc260_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 5) ordSrc261 ordSrc261_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 6) ordSrc262 ordSrc262_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 7) ordSrc263 ordSrc263_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 8) ordSrc264 ordSrc264_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 9) ordSrc265 ordSrc265_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 10) ordSrc266 ordSrc266_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 11) ordSrc267 ordSrc267_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 12) ordSrc268 ordSrc268_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 13) ordSrc269 ordSrc269_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 14) ordSrc270 ordSrc270_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 15) ordSrc271 ordSrc271_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 16) ordSrc272 ordSrc272_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 17) ordSrc273 ordSrc273_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 18) ordSrc274 ordSrc274_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 19) ordSrc275 ordSrc275_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 20) ordSrc276 ordSrc276_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 21) ordSrc277 ordSrc277_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 22) ordSrc278 ordSrc278_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 23) ordSrc279 ordSrc279_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 24) ordSrc280 ordSrc280_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 25) ordSrc281 ordSrc281_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 26) ordSrc282 ordSrc282_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 27) ordSrc283 ordSrc283_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 28) ordSrc284 ordSrc284_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 29) ordSrc285 ordSrc285_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 30) ordSrc286 ordSrc286_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_8 31) ordSrc287 ordSrc287_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_9_ok : (checkOrdOpt (ordRowGet_9 0) ordSrc288 && checkOrdOpt (ordRowGet_9 1) ordSrc289 && checkOrdOpt (ordRowGet_9 2) ordSrc290 && checkOrdOpt (ordRowGet_9 3) ordSrc291 && checkOrdOpt (ordRowGet_9 4) ordSrc292 && checkOrdOpt (ordRowGet_9 5) ordSrc293 && checkOrdOpt (ordRowGet_9 6) ordSrc294 && checkOrdOpt (ordRowGet_9 7) ordSrc295 && checkOrdOpt (ordRowGet_9 8) ordSrc296 && checkOrdOpt (ordRowGet_9 9) ordSrc297 && checkOrdOpt (ordRowGet_9 10) ordSrc298 && checkOrdOpt (ordRowGet_9 11) ordSrc299 && checkOrdOpt (ordRowGet_9 12) ordSrc300 && checkOrdOpt (ordRowGet_9 13) ordSrc301 && checkOrdOpt (ordRowGet_9 14) ordSrc302 && checkOrdOpt (ordRowGet_9 15) ordSrc303 && checkOrdOpt (ordRowGet_9 16) ordSrc304 && checkOrdOpt (ordRowGet_9 17) ordSrc305 && checkOrdOpt (ordRowGet_9 18) ordSrc306 && checkOrdOpt (ordRowGet_9 19) ordSrc307 && checkOrdOpt (ordRowGet_9 20) ordSrc308 && checkOrdOpt (ordRowGet_9 21) ordSrc309 && checkOrdOpt (ordRowGet_9 22) ordSrc310 && checkOrdOpt (ordRowGet_9 23) ordSrc311 && checkOrdOpt (ordRowGet_9 24) ordSrc312 && checkOrdOpt (ordRowGet_9 25) ordSrc313 && checkOrdOpt (ordRowGet_9 26) ordSrc314 && checkOrdOpt (ordRowGet_9 27) ordSrc315 && checkOrdOpt (ordRowGet_9 28) ordSrc316 && checkOrdOpt (ordRowGet_9 29) ordSrc317 && checkOrdOpt (ordRowGet_9 30) ordSrc318 && checkOrdOpt (ordRowGet_9 31) ordSrc319) = true := by decide +kernel
public theorem ordRowGet_9_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_9 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_9_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 0) ordSrc288 ordSrc288_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 1) ordSrc289 ordSrc289_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 2) ordSrc290 ordSrc290_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 3) ordSrc291 ordSrc291_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 4) ordSrc292 ordSrc292_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 5) ordSrc293 ordSrc293_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 6) ordSrc294 ordSrc294_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 7) ordSrc295 ordSrc295_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 8) ordSrc296 ordSrc296_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 9) ordSrc297 ordSrc297_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 10) ordSrc298 ordSrc298_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 11) ordSrc299 ordSrc299_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 12) ordSrc300 ordSrc300_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 13) ordSrc301 ordSrc301_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 14) ordSrc302 ordSrc302_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 15) ordSrc303 ordSrc303_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 16) ordSrc304 ordSrc304_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 17) ordSrc305 ordSrc305_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 18) ordSrc306 ordSrc306_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 19) ordSrc307 ordSrc307_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 20) ordSrc308 ordSrc308_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 21) ordSrc309 ordSrc309_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 22) ordSrc310 ordSrc310_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 23) ordSrc311 ordSrc311_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 24) ordSrc312 ordSrc312_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 25) ordSrc313 ordSrc313_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 26) ordSrc314 ordSrc314_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 27) ordSrc315 ordSrc315_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 28) ordSrc316 ordSrc316_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 29) ordSrc317 ordSrc317_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 30) ordSrc318 ordSrc318_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_9 31) ordSrc319 ordSrc319_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_10_ok : (checkOrdOpt (ordRowGet_10 0) ordSrc320 && checkOrdOpt (ordRowGet_10 1) ordSrc321 && checkOrdOpt (ordRowGet_10 2) ordSrc322 && checkOrdOpt (ordRowGet_10 3) ordSrc323 && checkOrdOpt (ordRowGet_10 4) ordSrc324 && checkOrdOpt (ordRowGet_10 5) ordSrc325 && checkOrdOpt (ordRowGet_10 6) ordSrc326 && checkOrdOpt (ordRowGet_10 7) ordSrc327 && checkOrdOpt (ordRowGet_10 8) ordSrc328 && checkOrdOpt (ordRowGet_10 9) ordSrc329 && checkOrdOpt (ordRowGet_10 10) ordSrc330 && checkOrdOpt (ordRowGet_10 11) ordSrc331 && checkOrdOpt (ordRowGet_10 12) ordSrc332 && checkOrdOpt (ordRowGet_10 13) ordSrc333 && checkOrdOpt (ordRowGet_10 14) ordSrc334 && checkOrdOpt (ordRowGet_10 15) ordSrc335 && checkOrdOpt (ordRowGet_10 16) ordSrc336 && checkOrdOpt (ordRowGet_10 17) ordSrc337 && checkOrdOpt (ordRowGet_10 18) ordSrc338 && checkOrdOpt (ordRowGet_10 19) ordSrc339 && checkOrdOpt (ordRowGet_10 20) ordSrc340 && checkOrdOpt (ordRowGet_10 21) ordSrc341 && checkOrdOpt (ordRowGet_10 22) ordSrc342 && checkOrdOpt (ordRowGet_10 23) ordSrc343 && checkOrdOpt (ordRowGet_10 24) ordSrc344 && checkOrdOpt (ordRowGet_10 25) ordSrc345 && checkOrdOpt (ordRowGet_10 26) ordSrc346 && checkOrdOpt (ordRowGet_10 27) ordSrc347 && checkOrdOpt (ordRowGet_10 28) ordSrc348 && checkOrdOpt (ordRowGet_10 29) ordSrc349 && checkOrdOpt (ordRowGet_10 30) ordSrc350 && checkOrdOpt (ordRowGet_10 31) ordSrc351) = true := by decide +kernel
public theorem ordRowGet_10_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_10 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_10_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 0) ordSrc320 ordSrc320_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 1) ordSrc321 ordSrc321_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 2) ordSrc322 ordSrc322_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 3) ordSrc323 ordSrc323_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 4) ordSrc324 ordSrc324_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 5) ordSrc325 ordSrc325_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 6) ordSrc326 ordSrc326_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 7) ordSrc327 ordSrc327_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 8) ordSrc328 ordSrc328_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 9) ordSrc329 ordSrc329_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 10) ordSrc330 ordSrc330_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 11) ordSrc331 ordSrc331_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 12) ordSrc332 ordSrc332_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 13) ordSrc333 ordSrc333_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 14) ordSrc334 ordSrc334_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 15) ordSrc335 ordSrc335_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 16) ordSrc336 ordSrc336_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 17) ordSrc337 ordSrc337_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 18) ordSrc338 ordSrc338_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 19) ordSrc339 ordSrc339_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 20) ordSrc340 ordSrc340_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 21) ordSrc341 ordSrc341_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 22) ordSrc342 ordSrc342_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 23) ordSrc343 ordSrc343_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 24) ordSrc344 ordSrc344_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 25) ordSrc345 ordSrc345_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 26) ordSrc346 ordSrc346_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 27) ordSrc347 ordSrc347_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 28) ordSrc348 ordSrc348_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 29) ordSrc349 ordSrc349_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 30) ordSrc350 ordSrc350_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_10 31) ordSrc351 ordSrc351_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_11_ok : (checkOrdOpt (ordRowGet_11 0) ordSrc352 && checkOrdOpt (ordRowGet_11 1) ordSrc353 && checkOrdOpt (ordRowGet_11 2) ordSrc354 && checkOrdOpt (ordRowGet_11 3) ordSrc355 && checkOrdOpt (ordRowGet_11 4) ordSrc356 && checkOrdOpt (ordRowGet_11 5) ordSrc357 && checkOrdOpt (ordRowGet_11 6) ordSrc358 && checkOrdOpt (ordRowGet_11 7) ordSrc359 && checkOrdOpt (ordRowGet_11 8) ordSrc360 && checkOrdOpt (ordRowGet_11 9) ordSrc361 && checkOrdOpt (ordRowGet_11 10) ordSrc362 && checkOrdOpt (ordRowGet_11 11) ordSrc363 && checkOrdOpt (ordRowGet_11 12) ordSrc364 && checkOrdOpt (ordRowGet_11 13) ordSrc365 && checkOrdOpt (ordRowGet_11 14) ordSrc366 && checkOrdOpt (ordRowGet_11 15) ordSrc367 && checkOrdOpt (ordRowGet_11 16) ordSrc368 && checkOrdOpt (ordRowGet_11 17) ordSrc369 && checkOrdOpt (ordRowGet_11 18) ordSrc370 && checkOrdOpt (ordRowGet_11 19) ordSrc371 && checkOrdOpt (ordRowGet_11 20) ordSrc372 && checkOrdOpt (ordRowGet_11 21) ordSrc373 && checkOrdOpt (ordRowGet_11 22) ordSrc374 && checkOrdOpt (ordRowGet_11 23) ordSrc375 && checkOrdOpt (ordRowGet_11 24) ordSrc376 && checkOrdOpt (ordRowGet_11 25) ordSrc377 && checkOrdOpt (ordRowGet_11 26) ordSrc378 && checkOrdOpt (ordRowGet_11 27) ordSrc379 && checkOrdOpt (ordRowGet_11 28) ordSrc380 && checkOrdOpt (ordRowGet_11 29) ordSrc381 && checkOrdOpt (ordRowGet_11 30) ordSrc382 && checkOrdOpt (ordRowGet_11 31) ordSrc383) = true := by decide +kernel
public theorem ordRowGet_11_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_11 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_11_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 0) ordSrc352 ordSrc352_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 1) ordSrc353 ordSrc353_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 2) ordSrc354 ordSrc354_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 3) ordSrc355 ordSrc355_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 4) ordSrc356 ordSrc356_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 5) ordSrc357 ordSrc357_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 6) ordSrc358 ordSrc358_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 7) ordSrc359 ordSrc359_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 8) ordSrc360 ordSrc360_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 9) ordSrc361 ordSrc361_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 10) ordSrc362 ordSrc362_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 11) ordSrc363 ordSrc363_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 12) ordSrc364 ordSrc364_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 13) ordSrc365 ordSrc365_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 14) ordSrc366 ordSrc366_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 15) ordSrc367 ordSrc367_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 16) ordSrc368 ordSrc368_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 17) ordSrc369 ordSrc369_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 18) ordSrc370 ordSrc370_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 19) ordSrc371 ordSrc371_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 20) ordSrc372 ordSrc372_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 21) ordSrc373 ordSrc373_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 22) ordSrc374 ordSrc374_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 23) ordSrc375 ordSrc375_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 24) ordSrc376 ordSrc376_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 25) ordSrc377 ordSrc377_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 26) ordSrc378 ordSrc378_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 27) ordSrc379 ordSrc379_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 28) ordSrc380 ordSrc380_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 29) ordSrc381 ordSrc381_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 30) ordSrc382 ordSrc382_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_11 31) ordSrc383 ordSrc383_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_12_ok : (checkOrdOpt (ordRowGet_12 0) ordSrc384 && checkOrdOpt (ordRowGet_12 1) ordSrc385 && checkOrdOpt (ordRowGet_12 2) ordSrc386 && checkOrdOpt (ordRowGet_12 3) ordSrc387 && checkOrdOpt (ordRowGet_12 4) ordSrc388 && checkOrdOpt (ordRowGet_12 5) ordSrc389 && checkOrdOpt (ordRowGet_12 6) ordSrc390 && checkOrdOpt (ordRowGet_12 7) ordSrc391 && checkOrdOpt (ordRowGet_12 8) ordSrc392 && checkOrdOpt (ordRowGet_12 9) ordSrc393 && checkOrdOpt (ordRowGet_12 10) ordSrc394 && checkOrdOpt (ordRowGet_12 11) ordSrc395 && checkOrdOpt (ordRowGet_12 12) ordSrc396 && checkOrdOpt (ordRowGet_12 13) ordSrc397 && checkOrdOpt (ordRowGet_12 14) ordSrc398 && checkOrdOpt (ordRowGet_12 15) ordSrc399 && checkOrdOpt (ordRowGet_12 16) ordSrc400 && checkOrdOpt (ordRowGet_12 17) ordSrc401 && checkOrdOpt (ordRowGet_12 18) ordSrc402 && checkOrdOpt (ordRowGet_12 19) ordSrc403 && checkOrdOpt (ordRowGet_12 20) ordSrc404 && checkOrdOpt (ordRowGet_12 21) ordSrc405 && checkOrdOpt (ordRowGet_12 22) ordSrc406 && checkOrdOpt (ordRowGet_12 23) ordSrc407 && checkOrdOpt (ordRowGet_12 24) ordSrc408 && checkOrdOpt (ordRowGet_12 25) ordSrc409 && checkOrdOpt (ordRowGet_12 26) ordSrc410 && checkOrdOpt (ordRowGet_12 27) ordSrc411 && checkOrdOpt (ordRowGet_12 28) ordSrc412 && checkOrdOpt (ordRowGet_12 29) ordSrc413 && checkOrdOpt (ordRowGet_12 30) ordSrc414 && checkOrdOpt (ordRowGet_12 31) ordSrc415) = true := by decide +kernel
public theorem ordRowGet_12_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_12 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_12_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 0) ordSrc384 ordSrc384_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 1) ordSrc385 ordSrc385_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 2) ordSrc386 ordSrc386_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 3) ordSrc387 ordSrc387_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 4) ordSrc388 ordSrc388_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 5) ordSrc389 ordSrc389_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 6) ordSrc390 ordSrc390_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 7) ordSrc391 ordSrc391_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 8) ordSrc392 ordSrc392_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 9) ordSrc393 ordSrc393_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 10) ordSrc394 ordSrc394_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 11) ordSrc395 ordSrc395_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 12) ordSrc396 ordSrc396_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 13) ordSrc397 ordSrc397_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 14) ordSrc398 ordSrc398_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 15) ordSrc399 ordSrc399_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 16) ordSrc400 ordSrc400_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 17) ordSrc401 ordSrc401_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 18) ordSrc402 ordSrc402_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 19) ordSrc403 ordSrc403_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 20) ordSrc404 ordSrc404_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 21) ordSrc405 ordSrc405_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 22) ordSrc406 ordSrc406_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 23) ordSrc407 ordSrc407_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 24) ordSrc408 ordSrc408_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 25) ordSrc409 ordSrc409_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 26) ordSrc410 ordSrc410_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 27) ordSrc411 ordSrc411_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 28) ordSrc412 ordSrc412_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 29) ordSrc413 ordSrc413_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 30) ordSrc414 ordSrc414_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_12 31) ordSrc415 ordSrc415_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_13_ok : (checkOrdOpt (ordRowGet_13 0) ordSrc416 && checkOrdOpt (ordRowGet_13 1) ordSrc417 && checkOrdOpt (ordRowGet_13 2) ordSrc418 && checkOrdOpt (ordRowGet_13 3) ordSrc419 && checkOrdOpt (ordRowGet_13 4) ordSrc420 && checkOrdOpt (ordRowGet_13 5) ordSrc421 && checkOrdOpt (ordRowGet_13 6) ordSrc422 && checkOrdOpt (ordRowGet_13 7) ordSrc423 && checkOrdOpt (ordRowGet_13 8) ordSrc424 && checkOrdOpt (ordRowGet_13 9) ordSrc425 && checkOrdOpt (ordRowGet_13 10) ordSrc426 && checkOrdOpt (ordRowGet_13 11) ordSrc427 && checkOrdOpt (ordRowGet_13 12) ordSrc428 && checkOrdOpt (ordRowGet_13 13) ordSrc429 && checkOrdOpt (ordRowGet_13 14) ordSrc430 && checkOrdOpt (ordRowGet_13 15) ordSrc431 && checkOrdOpt (ordRowGet_13 16) ordSrc432 && checkOrdOpt (ordRowGet_13 17) ordSrc433 && checkOrdOpt (ordRowGet_13 18) ordSrc434 && checkOrdOpt (ordRowGet_13 19) ordSrc435 && checkOrdOpt (ordRowGet_13 20) ordSrc436 && checkOrdOpt (ordRowGet_13 21) ordSrc437 && checkOrdOpt (ordRowGet_13 22) ordSrc438 && checkOrdOpt (ordRowGet_13 23) ordSrc439 && checkOrdOpt (ordRowGet_13 24) ordSrc440 && checkOrdOpt (ordRowGet_13 25) ordSrc441 && checkOrdOpt (ordRowGet_13 26) ordSrc442 && checkOrdOpt (ordRowGet_13 27) ordSrc443 && checkOrdOpt (ordRowGet_13 28) ordSrc444 && checkOrdOpt (ordRowGet_13 29) ordSrc445 && checkOrdOpt (ordRowGet_13 30) ordSrc446 && checkOrdOpt (ordRowGet_13 31) ordSrc447) = true := by decide +kernel
public theorem ordRowGet_13_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_13 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_13_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 0) ordSrc416 ordSrc416_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 1) ordSrc417 ordSrc417_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 2) ordSrc418 ordSrc418_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 3) ordSrc419 ordSrc419_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 4) ordSrc420 ordSrc420_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 5) ordSrc421 ordSrc421_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 6) ordSrc422 ordSrc422_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 7) ordSrc423 ordSrc423_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 8) ordSrc424 ordSrc424_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 9) ordSrc425 ordSrc425_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 10) ordSrc426 ordSrc426_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 11) ordSrc427 ordSrc427_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 12) ordSrc428 ordSrc428_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 13) ordSrc429 ordSrc429_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 14) ordSrc430 ordSrc430_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 15) ordSrc431 ordSrc431_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 16) ordSrc432 ordSrc432_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 17) ordSrc433 ordSrc433_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 18) ordSrc434 ordSrc434_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 19) ordSrc435 ordSrc435_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 20) ordSrc436 ordSrc436_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 21) ordSrc437 ordSrc437_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 22) ordSrc438 ordSrc438_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 23) ordSrc439 ordSrc439_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 24) ordSrc440 ordSrc440_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 25) ordSrc441 ordSrc441_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 26) ordSrc442 ordSrc442_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 27) ordSrc443 ordSrc443_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 28) ordSrc444 ordSrc444_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 29) ordSrc445 ordSrc445_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 30) ordSrc446 ordSrc446_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_13 31) ordSrc447 ordSrc447_ok hall.2 c h
  | _ + 32, h => cases h

end MartonPFR.CertInner
