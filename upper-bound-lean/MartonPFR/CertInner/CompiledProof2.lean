module

public import MartonPFR.CertInner.CompiledLib
import MartonPFR.CertInner.OrdSources44p8
import MartonPFR.CertInner.OrdSources44p9
import MartonPFR.CertInner.OrdSources45p0
import MartonPFR.CertInner.OrdSources45p2
import MartonPFR.CertInner.OrdSources45p3
import MartonPFR.CertInner.OrdSources45p4
import MartonPFR.CertInner.OrdSources45p6
import MartonPFR.CertInner.OrdSources45p7
import MartonPFR.CertInner.OrdSources45p8
import MartonPFR.CertInner.OrdSources45s
import MartonPFR.CertInner.OrdSources46p0
import MartonPFR.CertInner.OrdSources46p1
import MartonPFR.CertInner.OrdSources46p2
import MartonPFR.CertInner.OrdSources46p3
import MartonPFR.CertInner.OrdSources46p7
import MartonPFR.CertInner.OrdSources46p9
import MartonPFR.CertInner.OrdSources46s
import MartonPFR.CertInner.OrdSources47p0
import MartonPFR.CertInner.OrdSources47p1
import MartonPFR.CertInner.OrdSources47p2
import MartonPFR.CertInner.OrdSources47p3
import MartonPFR.CertInner.OrdSources47p4
import MartonPFR.CertInner.OrdSources47p5
import MartonPFR.CertInner.OrdSources47p6
import MartonPFR.CertInner.OrdSources47p7
import MartonPFR.CertInner.OrdSources47p8
import MartonPFR.CertInner.OrdSources47p9
import MartonPFR.CertInner.OrdSources48
import MartonPFR.CertInner.OrdSources49
import MartonPFR.CertInner.OrdSources50
import MartonPFR.CertInner.OrdSources51
import MartonPFR.CertInner.OrdSources52
import MartonPFR.CertInner.OrdSources53
import MartonPFR.CertInner.OrdSources54
import MartonPFR.CertInner.OrdSources55
import MartonPFR.CertInner.OrdSources56
import MartonPFR.CertInner.OrdSources57
import MartonPFR.CertInner.OrdSources58
import MartonPFR.CertInner.OrdSources59
import MartonPFR.CertInner.OrdSources60
import MartonPFR.CertInner.OrdSources61
import MartonPFR.CertInner.OrdSources62
import MartonPFR.CertInner.OrdSources63
import MartonPFR.CertInner.OrdSources64
import MartonPFR.CertInner.OrdSources65
import MartonPFR.CertInner.OrdSources66
import MartonPFR.CertInner.OrdSources67
import MartonPFR.CertKL.Step0

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

private theorem ordChunk_14_ok : (checkOrdOpt (ordRowGet_14 0) ordSrc448 && checkOrdOpt (ordRowGet_14 1) ordSrc449 && checkOrdOpt (ordRowGet_14 2) ordSrc450 && checkOrdOpt (ordRowGet_14 3) ordSrc451 && checkOrdOpt (ordRowGet_14 4) ordSrc452 && checkOrdOpt (ordRowGet_14 5) ordSrc453 && checkOrdOpt (ordRowGet_14 6) ordSrc454 && checkOrdOpt (ordRowGet_14 7) ordSrc455 && checkOrdOpt (ordRowGet_14 8) ordSrc456 && checkOrdOpt (ordRowGet_14 9) ordSrc457 && checkOrdOpt (ordRowGet_14 10) ordSrc458 && checkOrdOpt (ordRowGet_14 11) ordSrc459 && checkOrdOpt (ordRowGet_14 12) ordSrc460 && checkOrdOpt (ordRowGet_14 13) ordSrc461 && checkOrdOpt (ordRowGet_14 14) ordSrc462 && checkOrdOpt (ordRowGet_14 15) ordSrc463 && checkOrdOpt (ordRowGet_14 16) ordSrc464 && checkOrdOpt (ordRowGet_14 17) ordSrc465 && checkOrdOpt (ordRowGet_14 18) ordSrc466 && checkOrdOpt (ordRowGet_14 19) ordSrc467 && checkOrdOpt (ordRowGet_14 20) ordSrc468 && checkOrdOpt (ordRowGet_14 21) ordSrc469 && checkOrdOpt (ordRowGet_14 22) ordSrc470 && checkOrdOpt (ordRowGet_14 23) ordSrc471 && checkOrdOpt (ordRowGet_14 24) ordSrc472 && checkOrdOpt (ordRowGet_14 25) ordSrc473 && checkOrdOpt (ordRowGet_14 26) ordSrc474 && checkOrdOpt (ordRowGet_14 27) ordSrc475 && checkOrdOpt (ordRowGet_14 28) ordSrc476 && checkOrdOpt (ordRowGet_14 29) ordSrc477 && checkOrdOpt (ordRowGet_14 30) ordSrc478 && checkOrdOpt (ordRowGet_14 31) ordSrc479) = true := by decide +kernel
public theorem ordRowGet_14_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_14 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_14_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 0) ordSrc448 ordSrc448_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 1) ordSrc449 ordSrc449_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 2) ordSrc450 ordSrc450_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 3) ordSrc451 ordSrc451_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 4) ordSrc452 ordSrc452_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 5) ordSrc453 ordSrc453_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 6) ordSrc454 ordSrc454_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 7) ordSrc455 ordSrc455_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 8) ordSrc456 ordSrc456_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 9) ordSrc457 ordSrc457_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 10) ordSrc458 ordSrc458_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 11) ordSrc459 ordSrc459_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 12) ordSrc460 ordSrc460_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 13) ordSrc461 ordSrc461_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 14) ordSrc462 ordSrc462_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 15) ordSrc463 ordSrc463_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 16) ordSrc464 ordSrc464_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 17) ordSrc465 ordSrc465_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 18) ordSrc466 ordSrc466_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 19) ordSrc467 ordSrc467_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 20) ordSrc468 ordSrc468_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 21) ordSrc469 ordSrc469_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 22) ordSrc470 ordSrc470_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 23) ordSrc471 ordSrc471_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 24) ordSrc472 ordSrc472_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 25) ordSrc473 ordSrc473_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 26) ordSrc474 ordSrc474_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 27) ordSrc475 ordSrc475_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 28) ordSrc476 ordSrc476_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 29) ordSrc477 ordSrc477_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 30) ordSrc478 ordSrc478_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_14 31) ordSrc479 ordSrc479_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_15_ok : (checkOrdOpt (ordRowGet_15 0) ordSrc480 && checkOrdOpt (ordRowGet_15 1) ordSrc481 && checkOrdOpt (ordRowGet_15 2) ordSrc482 && checkOrdOpt (ordRowGet_15 3) ordSrc483 && checkOrdOpt (ordRowGet_15 4) ordSrc484 && checkOrdOpt (ordRowGet_15 5) ordSrc485 && checkOrdOpt (ordRowGet_15 6) ordSrc486 && checkOrdOpt (ordRowGet_15 7) ordSrc487 && checkOrdOpt (ordRowGet_15 8) ordSrc488 && checkOrdOpt (ordRowGet_15 9) ordSrc489 && checkOrdOpt (ordRowGet_15 10) ordSrc490 && checkOrdOpt (ordRowGet_15 11) ordSrc491 && checkOrdOpt (ordRowGet_15 12) ordSrc492 && checkOrdOpt (ordRowGet_15 13) ordSrc493 && checkOrdOpt (ordRowGet_15 14) ordSrc494 && checkOrdOpt (ordRowGet_15 15) ordSrc495 && checkOrdOpt (ordRowGet_15 16) ordSrc496 && checkOrdOpt (ordRowGet_15 17) ordSrc497 && checkOrdOpt (ordRowGet_15 18) ordSrc498 && checkOrdOpt (ordRowGet_15 19) ordSrc499 && checkOrdOpt (ordRowGet_15 20) ordSrc500 && checkOrdOpt (ordRowGet_15 21) ordSrc501 && checkOrdOpt (ordRowGet_15 22) ordSrc502 && checkOrdOpt (ordRowGet_15 23) ordSrc503 && checkOrdOpt (ordRowGet_15 24) ordSrc504 && checkOrdOpt (ordRowGet_15 25) ordSrc505 && checkOrdOpt (ordRowGet_15 26) ordSrc506 && checkOrdOpt (ordRowGet_15 27) ordSrc507 && checkOrdOpt (ordRowGet_15 28) ordSrc508 && checkOrdOpt (ordRowGet_15 29) ordSrc509 && checkOrdOpt (ordRowGet_15 30) ordSrc510 && checkOrdOpt (ordRowGet_15 31) ordSrc511) = true := by decide +kernel
public theorem ordRowGet_15_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_15 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_15_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 0) ordSrc480 ordSrc480_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 1) ordSrc481 ordSrc481_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 2) ordSrc482 ordSrc482_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 3) ordSrc483 ordSrc483_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 4) ordSrc484 ordSrc484_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 5) ordSrc485 ordSrc485_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 6) ordSrc486 ordSrc486_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 7) ordSrc487 ordSrc487_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 8) ordSrc488 ordSrc488_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 9) ordSrc489 ordSrc489_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 10) ordSrc490 ordSrc490_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 11) ordSrc491 ordSrc491_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 12) ordSrc492 ordSrc492_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 13) ordSrc493 ordSrc493_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 14) ordSrc494 ordSrc494_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 15) ordSrc495 ordSrc495_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 16) ordSrc496 ordSrc496_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 17) ordSrc497 ordSrc497_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 18) ordSrc498 ordSrc498_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 19) ordSrc499 ordSrc499_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 20) ordSrc500 ordSrc500_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 21) ordSrc501 ordSrc501_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 22) ordSrc502 ordSrc502_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 23) ordSrc503 ordSrc503_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 24) ordSrc504 ordSrc504_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 25) ordSrc505 ordSrc505_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 26) ordSrc506 ordSrc506_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 27) ordSrc507 ordSrc507_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 28) ordSrc508 ordSrc508_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 29) ordSrc509 ordSrc509_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 30) ordSrc510 ordSrc510_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_15 31) ordSrc511 ordSrc511_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_16_ok : (checkOrdOpt (ordRowGet_16 0) ordSrc512 && checkOrdOpt (ordRowGet_16 1) ordSrc513 && checkOrdOpt (ordRowGet_16 2) ordSrc514 && checkOrdOpt (ordRowGet_16 3) ordSrc515 && checkOrdOpt (ordRowGet_16 4) ordSrc516 && checkOrdOpt (ordRowGet_16 5) ordSrc517 && checkOrdOpt (ordRowGet_16 6) ordSrc518 && checkOrdOpt (ordRowGet_16 7) ordSrc519 && checkOrdOpt (ordRowGet_16 8) ordSrc520 && checkOrdOpt (ordRowGet_16 9) ordSrc521 && checkOrdOpt (ordRowGet_16 10) ordSrc522 && checkOrdOpt (ordRowGet_16 11) ordSrc523 && checkOrdOpt (ordRowGet_16 12) ordSrc524 && checkOrdOpt (ordRowGet_16 13) ordSrc525 && checkOrdOpt (ordRowGet_16 14) ordSrc526 && checkOrdOpt (ordRowGet_16 15) ordSrc527 && checkOrdOpt (ordRowGet_16 16) ordSrc528 && checkOrdOpt (ordRowGet_16 17) ordSrc529 && checkOrdOpt (ordRowGet_16 18) ordSrc530 && checkOrdOpt (ordRowGet_16 19) ordSrc531 && checkOrdOpt (ordRowGet_16 20) ordSrc532 && checkOrdOpt (ordRowGet_16 21) ordSrc533 && checkOrdOpt (ordRowGet_16 22) ordSrc534 && checkOrdOpt (ordRowGet_16 23) ordSrc535 && checkOrdOpt (ordRowGet_16 24) ordSrc536 && checkOrdOpt (ordRowGet_16 25) ordSrc537 && checkOrdOpt (ordRowGet_16 26) ordSrc538 && checkOrdOpt (ordRowGet_16 27) ordSrc539 && checkOrdOpt (ordRowGet_16 28) ordSrc540 && checkOrdOpt (ordRowGet_16 29) ordSrc541 && checkOrdOpt (ordRowGet_16 30) ordSrc542 && checkOrdOpt (ordRowGet_16 31) ordSrc543) = true := by decide +kernel
public theorem ordRowGet_16_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_16 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_16_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 0) ordSrc512 ordSrc512_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 1) ordSrc513 ordSrc513_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 2) ordSrc514 ordSrc514_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 3) ordSrc515 ordSrc515_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 4) ordSrc516 ordSrc516_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 5) ordSrc517 ordSrc517_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 6) ordSrc518 ordSrc518_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 7) ordSrc519 ordSrc519_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 8) ordSrc520 ordSrc520_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 9) ordSrc521 ordSrc521_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 10) ordSrc522 ordSrc522_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 11) ordSrc523 ordSrc523_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 12) ordSrc524 ordSrc524_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 13) ordSrc525 ordSrc525_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 14) ordSrc526 ordSrc526_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 15) ordSrc527 ordSrc527_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 16) ordSrc528 ordSrc528_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 17) ordSrc529 ordSrc529_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 18) ordSrc530 ordSrc530_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 19) ordSrc531 ordSrc531_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 20) ordSrc532 ordSrc532_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 21) ordSrc533 ordSrc533_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 22) ordSrc534 ordSrc534_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 23) ordSrc535 ordSrc535_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 24) ordSrc536 ordSrc536_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 25) ordSrc537 ordSrc537_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 26) ordSrc538 ordSrc538_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 27) ordSrc539 ordSrc539_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 28) ordSrc540 ordSrc540_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 29) ordSrc541 ordSrc541_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 30) ordSrc542 ordSrc542_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_16 31) ordSrc543 ordSrc543_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_17_ok : (checkOrdOpt (ordRowGet_17 0) ordSrc544 && checkOrdOpt (ordRowGet_17 1) ordSrc545 && checkOrdOpt (ordRowGet_17 2) ordSrc546 && checkOrdOpt (ordRowGet_17 3) ordSrc547 && checkOrdOpt (ordRowGet_17 4) ordSrc548 && checkOrdOpt (ordRowGet_17 5) ordSrc549 && checkOrdOpt (ordRowGet_17 6) ordSrc550 && checkOrdOpt (ordRowGet_17 7) ordSrc551 && checkOrdOpt (ordRowGet_17 8) ordSrc552 && checkOrdOpt (ordRowGet_17 9) ordSrc553 && checkOrdOpt (ordRowGet_17 10) ordSrc554 && checkOrdOpt (ordRowGet_17 11) ordSrc555 && checkOrdOpt (ordRowGet_17 12) ordSrc556 && checkOrdOpt (ordRowGet_17 13) ordSrc557 && checkOrdOpt (ordRowGet_17 14) ordSrc558 && checkOrdOpt (ordRowGet_17 15) ordSrc559 && checkOrdOpt (ordRowGet_17 16) ordSrc560 && checkOrdOpt (ordRowGet_17 17) ordSrc561 && checkOrdOpt (ordRowGet_17 18) ordSrc562 && checkOrdOpt (ordRowGet_17 19) ordSrc563 && checkOrdOpt (ordRowGet_17 20) ordSrc564 && checkOrdOpt (ordRowGet_17 21) ordSrc565 && checkOrdOpt (ordRowGet_17 22) ordSrc566 && checkOrdOpt (ordRowGet_17 23) ordSrc567 && checkOrdOpt (ordRowGet_17 24) ordSrc568 && checkOrdOpt (ordRowGet_17 25) ordSrc569 && checkOrdOpt (ordRowGet_17 26) ordSrc570 && checkOrdOpt (ordRowGet_17 27) ordSrc571 && checkOrdOpt (ordRowGet_17 28) ordSrc572 && checkOrdOpt (ordRowGet_17 29) ordSrc573 && checkOrdOpt (ordRowGet_17 30) ordSrc574 && checkOrdOpt (ordRowGet_17 31) ordSrc575) = true := by decide +kernel
public theorem ordRowGet_17_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_17 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_17_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 0) ordSrc544 ordSrc544_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 1) ordSrc545 ordSrc545_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 2) ordSrc546 ordSrc546_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 3) ordSrc547 ordSrc547_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 4) ordSrc548 ordSrc548_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 5) ordSrc549 ordSrc549_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 6) ordSrc550 ordSrc550_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 7) ordSrc551 ordSrc551_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 8) ordSrc552 ordSrc552_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 9) ordSrc553 ordSrc553_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 10) ordSrc554 ordSrc554_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 11) ordSrc555 ordSrc555_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 12) ordSrc556 ordSrc556_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 13) ordSrc557 ordSrc557_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 14) ordSrc558 ordSrc558_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 15) ordSrc559 ordSrc559_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 16) ordSrc560 ordSrc560_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 17) ordSrc561 ordSrc561_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 18) ordSrc562 ordSrc562_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 19) ordSrc563 ordSrc563_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 20) ordSrc564 ordSrc564_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 21) ordSrc565 ordSrc565_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 22) ordSrc566 ordSrc566_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 23) ordSrc567 ordSrc567_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 24) ordSrc568 ordSrc568_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 25) ordSrc569 ordSrc569_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 26) ordSrc570 ordSrc570_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 27) ordSrc571 ordSrc571_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 28) ordSrc572 ordSrc572_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 29) ordSrc573 ordSrc573_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 30) ordSrc574 ordSrc574_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_17 31) ordSrc575 ordSrc575_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_18_ok : (checkOrdOpt (ordRowGet_18 0) ordSrc576 && checkOrdOpt (ordRowGet_18 1) ordSrc577 && checkOrdOpt (ordRowGet_18 2) ordSrc578 && checkOrdOpt (ordRowGet_18 3) ordSrc579 && checkOrdOpt (ordRowGet_18 4) ordSrc580 && checkOrdOpt (ordRowGet_18 5) ordSrc581 && checkOrdOpt (ordRowGet_18 6) ordSrc582 && checkOrdOpt (ordRowGet_18 7) ordSrc583 && checkOrdOpt (ordRowGet_18 8) ordSrc584 && checkOrdOpt (ordRowGet_18 9) ordSrc585 && checkOrdOpt (ordRowGet_18 10) ordSrc586 && checkOrdOpt (ordRowGet_18 11) ordSrc587 && checkOrdOpt (ordRowGet_18 12) ordSrc588 && checkOrdOpt (ordRowGet_18 13) ordSrc589 && checkOrdOpt (ordRowGet_18 14) ordSrc590 && checkOrdOpt (ordRowGet_18 15) ordSrc591 && checkOrdOpt (ordRowGet_18 16) ordSrc592 && checkOrdOpt (ordRowGet_18 17) ordSrc593 && checkOrdOpt (ordRowGet_18 18) ordSrc594 && checkOrdOpt (ordRowGet_18 19) ordSrc595 && checkOrdOpt (ordRowGet_18 20) ordSrc596 && checkOrdOpt (ordRowGet_18 21) ordSrc597 && checkOrdOpt (ordRowGet_18 22) ordSrc598 && checkOrdOpt (ordRowGet_18 23) ordSrc599 && checkOrdOpt (ordRowGet_18 24) ordSrc600 && checkOrdOpt (ordRowGet_18 25) ordSrc601 && checkOrdOpt (ordRowGet_18 26) ordSrc602 && checkOrdOpt (ordRowGet_18 27) ordSrc603 && checkOrdOpt (ordRowGet_18 28) ordSrc604 && checkOrdOpt (ordRowGet_18 29) ordSrc605 && checkOrdOpt (ordRowGet_18 30) ordSrc606 && checkOrdOpt (ordRowGet_18 31) ordSrc607) = true := by decide +kernel
public theorem ordRowGet_18_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_18 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_18_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 0) ordSrc576 ordSrc576_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 1) ordSrc577 ordSrc577_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 2) ordSrc578 ordSrc578_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 3) ordSrc579 ordSrc579_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 4) ordSrc580 ordSrc580_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 5) ordSrc581 ordSrc581_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 6) ordSrc582 ordSrc582_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 7) ordSrc583 ordSrc583_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 8) ordSrc584 ordSrc584_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 9) ordSrc585 ordSrc585_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 10) ordSrc586 ordSrc586_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 11) ordSrc587 ordSrc587_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 12) ordSrc588 ordSrc588_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 13) ordSrc589 ordSrc589_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 14) ordSrc590 ordSrc590_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 15) ordSrc591 ordSrc591_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 16) ordSrc592 ordSrc592_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 17) ordSrc593 ordSrc593_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 18) ordSrc594 ordSrc594_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 19) ordSrc595 ordSrc595_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 20) ordSrc596 ordSrc596_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 21) ordSrc597 ordSrc597_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 22) ordSrc598 ordSrc598_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 23) ordSrc599 ordSrc599_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 24) ordSrc600 ordSrc600_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 25) ordSrc601 ordSrc601_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 26) ordSrc602 ordSrc602_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 27) ordSrc603 ordSrc603_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 28) ordSrc604 ordSrc604_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 29) ordSrc605 ordSrc605_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 30) ordSrc606 ordSrc606_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_18 31) ordSrc607 ordSrc607_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_19_ok : (checkOrdOpt (ordRowGet_19 0) ordSrc608 && checkOrdOpt (ordRowGet_19 1) ordSrc609 && checkOrdOpt (ordRowGet_19 2) ordSrc610 && checkOrdOpt (ordRowGet_19 3) ordSrc611 && checkOrdOpt (ordRowGet_19 4) ordSrc612 && checkOrdOpt (ordRowGet_19 5) ordSrc613 && checkOrdOpt (ordRowGet_19 6) ordSrc614 && checkOrdOpt (ordRowGet_19 7) ordSrc615 && checkOrdOpt (ordRowGet_19 8) ordSrc616 && checkOrdOpt (ordRowGet_19 9) ordSrc617 && checkOrdOpt (ordRowGet_19 10) ordSrc618 && checkOrdOpt (ordRowGet_19 11) ordSrc619 && checkOrdOpt (ordRowGet_19 12) ordSrc620 && checkOrdOpt (ordRowGet_19 13) ordSrc621 && checkOrdOpt (ordRowGet_19 14) ordSrc622 && checkOrdOpt (ordRowGet_19 15) ordSrc623 && checkOrdOpt (ordRowGet_19 16) ordSrc624 && checkOrdOpt (ordRowGet_19 17) ordSrc625 && checkOrdOpt (ordRowGet_19 18) ordSrc626 && checkOrdOpt (ordRowGet_19 19) ordSrc627 && checkOrdOpt (ordRowGet_19 20) ordSrc628 && checkOrdOpt (ordRowGet_19 21) ordSrc629 && checkOrdOpt (ordRowGet_19 22) ordSrc630 && checkOrdOpt (ordRowGet_19 23) ordSrc631 && checkOrdOpt (ordRowGet_19 24) ordSrc632 && checkOrdOpt (ordRowGet_19 25) ordSrc633 && checkOrdOpt (ordRowGet_19 26) ordSrc634 && checkOrdOpt (ordRowGet_19 27) ordSrc635 && checkOrdOpt (ordRowGet_19 28) ordSrc636 && checkOrdOpt (ordRowGet_19 29) ordSrc637 && checkOrdOpt (ordRowGet_19 30) ordSrc638 && checkOrdOpt (ordRowGet_19 31) ordSrc639) = true := by decide +kernel
public theorem ordRowGet_19_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_19 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_19_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 0) ordSrc608 ordSrc608_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 1) ordSrc609 ordSrc609_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 2) ordSrc610 ordSrc610_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 3) ordSrc611 ordSrc611_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 4) ordSrc612 ordSrc612_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 5) ordSrc613 ordSrc613_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 6) ordSrc614 ordSrc614_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 7) ordSrc615 ordSrc615_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 8) ordSrc616 ordSrc616_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 9) ordSrc617 ordSrc617_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 10) ordSrc618 ordSrc618_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 11) ordSrc619 ordSrc619_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 12) ordSrc620 ordSrc620_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 13) ordSrc621 ordSrc621_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 14) ordSrc622 ordSrc622_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 15) ordSrc623 ordSrc623_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 16) ordSrc624 ordSrc624_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 17) ordSrc625 ordSrc625_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 18) ordSrc626 ordSrc626_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 19) ordSrc627 ordSrc627_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 20) ordSrc628 ordSrc628_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 21) ordSrc629 ordSrc629_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 22) ordSrc630 ordSrc630_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 23) ordSrc631 ordSrc631_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 24) ordSrc632 ordSrc632_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 25) ordSrc633 ordSrc633_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 26) ordSrc634 ordSrc634_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 27) ordSrc635 ordSrc635_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 28) ordSrc636 ordSrc636_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 29) ordSrc637 ordSrc637_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 30) ordSrc638 ordSrc638_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_19 31) ordSrc639 ordSrc639_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_20_ok : (checkOrdOpt (ordRowGet_20 0) ordSrc640 && checkOrdOpt (ordRowGet_20 1) ordSrc641 && checkOrdOpt (ordRowGet_20 2) ordSrc642 && checkOrdOpt (ordRowGet_20 3) ordSrc643 && checkOrdOpt (ordRowGet_20 4) ordSrc644 && checkOrdOpt (ordRowGet_20 5) ordSrc645 && checkOrdOpt (ordRowGet_20 6) ordSrc646 && checkOrdOpt (ordRowGet_20 7) ordSrc647 && checkOrdOpt (ordRowGet_20 8) ordSrc648 && checkOrdOpt (ordRowGet_20 9) ordSrc649 && checkOrdOpt (ordRowGet_20 10) ordSrc650 && checkOrdOpt (ordRowGet_20 11) ordSrc651 && checkOrdOpt (ordRowGet_20 12) ordSrc652 && checkOrdOpt (ordRowGet_20 13) ordSrc653 && checkOrdOpt (ordRowGet_20 14) ordSrc654 && checkOrdOpt (ordRowGet_20 15) ordSrc655 && checkOrdOpt (ordRowGet_20 16) ordSrc656 && checkOrdOpt (ordRowGet_20 17) ordSrc657 && checkOrdOpt (ordRowGet_20 18) ordSrc658 && checkOrdOpt (ordRowGet_20 19) ordSrc659 && checkOrdOpt (ordRowGet_20 20) ordSrc660 && checkOrdOpt (ordRowGet_20 21) ordSrc661 && checkOrdOpt (ordRowGet_20 22) ordSrc662 && checkOrdOpt (ordRowGet_20 23) ordSrc663 && checkOrdOpt (ordRowGet_20 24) ordSrc664 && checkOrdOpt (ordRowGet_20 25) ordSrc665 && checkOrdOpt (ordRowGet_20 26) ordSrc666 && checkOrdOpt (ordRowGet_20 27) ordSrc667 && checkOrdOpt (ordRowGet_20 28) ordSrc668 && checkOrdOpt (ordRowGet_20 29) ordSrc669 && checkOrdOpt (ordRowGet_20 30) ordSrc670 && checkOrdOpt (ordRowGet_20 31) ordSrc671) = true := by decide +kernel
public theorem ordRowGet_20_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_20 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_20_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 0) ordSrc640 ordSrc640_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 1) ordSrc641 ordSrc641_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 2) ordSrc642 ordSrc642_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 3) ordSrc643 ordSrc643_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 4) ordSrc644 ordSrc644_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 5) ordSrc645 ordSrc645_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 6) ordSrc646 ordSrc646_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 7) ordSrc647 ordSrc647_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 8) ordSrc648 ordSrc648_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 9) ordSrc649 ordSrc649_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 10) ordSrc650 ordSrc650_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 11) ordSrc651 ordSrc651_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 12) ordSrc652 ordSrc652_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 13) ordSrc653 ordSrc653_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 14) ordSrc654 ordSrc654_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 15) ordSrc655 ordSrc655_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 16) ordSrc656 ordSrc656_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 17) ordSrc657 ordSrc657_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 18) ordSrc658 ordSrc658_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 19) ordSrc659 ordSrc659_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 20) ordSrc660 ordSrc660_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 21) ordSrc661 ordSrc661_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 22) ordSrc662 ordSrc662_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 23) ordSrc663 ordSrc663_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 24) ordSrc664 ordSrc664_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 25) ordSrc665 ordSrc665_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 26) ordSrc666 ordSrc666_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 27) ordSrc667 ordSrc667_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 28) ordSrc668 ordSrc668_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 29) ordSrc669 ordSrc669_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 30) ordSrc670 ordSrc670_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_20 31) ordSrc671 ordSrc671_ok hall.2 c h
  | _ + 32, h => cases h

end MartonPFR.CertInner
