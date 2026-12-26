module

public import MartonPFR.CertInner.CompiledLib
import MartonPFR.CertInner.OrdSources67
import MartonPFR.CertInner.OrdSources68
import MartonPFR.CertInner.OrdSources69
import MartonPFR.CertInner.OrdSources70
import MartonPFR.CertInner.OrdSources71
import MartonPFR.CertInner.OrdSources72
import MartonPFR.CertInner.OrdSources73
import MartonPFR.CertInner.OrdSources74
import MartonPFR.CertInner.OrdSources75
import MartonPFR.CertInner.OrdSources76
import MartonPFR.CertInner.OrdSources77
import MartonPFR.CertInner.OrdSources78
import MartonPFR.CertInner.OrdSources79
import MartonPFR.CertInner.OrdSources80
import MartonPFR.CertInner.OrdSources81
import MartonPFR.CertInner.OrdSources82
import MartonPFR.CertInner.OrdSources83
import MartonPFR.CertInner.OrdSources84
import MartonPFR.CertInner.OrdSources85
import MartonPFR.CertInner.OrdSources86
import MartonPFR.CertInner.OrdSources87
import MartonPFR.CertInner.OrdSources88
import MartonPFR.CertInner.OrdSources89
import MartonPFR.CertKL.Step1

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

private theorem ordChunk_21_ok : (checkOrdOpt (ordRowGet_21 0) ordSrc672 && checkOrdOpt (ordRowGet_21 1) ordSrc673 && checkOrdOpt (ordRowGet_21 2) ordSrc674 && checkOrdOpt (ordRowGet_21 3) ordSrc675 && checkOrdOpt (ordRowGet_21 4) ordSrc676 && checkOrdOpt (ordRowGet_21 5) ordSrc677 && checkOrdOpt (ordRowGet_21 6) ordSrc678 && checkOrdOpt (ordRowGet_21 7) ordSrc679 && checkOrdOpt (ordRowGet_21 8) ordSrc680 && checkOrdOpt (ordRowGet_21 9) ordSrc681 && checkOrdOpt (ordRowGet_21 10) ordSrc682 && checkOrdOpt (ordRowGet_21 11) ordSrc683 && checkOrdOpt (ordRowGet_21 12) ordSrc684 && checkOrdOpt (ordRowGet_21 13) ordSrc685 && checkOrdOpt (ordRowGet_21 14) ordSrc686 && checkOrdOpt (ordRowGet_21 15) ordSrc687 && checkOrdOpt (ordRowGet_21 16) ordSrc688 && checkOrdOpt (ordRowGet_21 17) ordSrc689 && checkOrdOpt (ordRowGet_21 18) ordSrc690 && checkOrdOpt (ordRowGet_21 19) ordSrc691 && checkOrdOpt (ordRowGet_21 20) ordSrc692 && checkOrdOpt (ordRowGet_21 21) ordSrc693 && checkOrdOpt (ordRowGet_21 22) ordSrc694 && checkOrdOpt (ordRowGet_21 23) ordSrc695 && checkOrdOpt (ordRowGet_21 24) ordSrc696 && checkOrdOpt (ordRowGet_21 25) ordSrc697 && checkOrdOpt (ordRowGet_21 26) ordSrc698 && checkOrdOpt (ordRowGet_21 27) ordSrc699 && checkOrdOpt (ordRowGet_21 28) ordSrc700 && checkOrdOpt (ordRowGet_21 29) ordSrc701 && checkOrdOpt (ordRowGet_21 30) ordSrc702 && checkOrdOpt (ordRowGet_21 31) ordSrc703) = true := by decide +kernel
public theorem ordRowGet_21_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_21 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_21_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 0) ordSrc672 ordSrc672_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 1) ordSrc673 ordSrc673_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 2) ordSrc674 ordSrc674_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 3) ordSrc675 ordSrc675_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 4) ordSrc676 ordSrc676_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 5) ordSrc677 ordSrc677_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 6) ordSrc678 ordSrc678_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 7) ordSrc679 ordSrc679_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 8) ordSrc680 ordSrc680_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 9) ordSrc681 ordSrc681_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 10) ordSrc682 ordSrc682_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 11) ordSrc683 ordSrc683_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 12) ordSrc684 ordSrc684_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 13) ordSrc685 ordSrc685_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 14) ordSrc686 ordSrc686_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 15) ordSrc687 ordSrc687_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 16) ordSrc688 ordSrc688_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 17) ordSrc689 ordSrc689_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 18) ordSrc690 ordSrc690_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 19) ordSrc691 ordSrc691_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 20) ordSrc692 ordSrc692_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 21) ordSrc693 ordSrc693_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 22) ordSrc694 ordSrc694_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 23) ordSrc695 ordSrc695_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 24) ordSrc696 ordSrc696_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 25) ordSrc697 ordSrc697_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 26) ordSrc698 ordSrc698_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 27) ordSrc699 ordSrc699_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 28) ordSrc700 ordSrc700_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 29) ordSrc701 ordSrc701_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 30) ordSrc702 ordSrc702_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_21 31) ordSrc703 ordSrc703_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_22_ok : (checkOrdOpt (ordRowGet_22 0) ordSrc704 && checkOrdOpt (ordRowGet_22 1) ordSrc705 && checkOrdOpt (ordRowGet_22 2) ordSrc706 && checkOrdOpt (ordRowGet_22 3) ordSrc707 && checkOrdOpt (ordRowGet_22 4) ordSrc708 && checkOrdOpt (ordRowGet_22 5) ordSrc709 && checkOrdOpt (ordRowGet_22 6) ordSrc710 && checkOrdOpt (ordRowGet_22 7) ordSrc711 && checkOrdOpt (ordRowGet_22 8) ordSrc712 && checkOrdOpt (ordRowGet_22 9) ordSrc713 && checkOrdOpt (ordRowGet_22 10) ordSrc714 && checkOrdOpt (ordRowGet_22 11) ordSrc715 && checkOrdOpt (ordRowGet_22 12) ordSrc716 && checkOrdOpt (ordRowGet_22 13) ordSrc717 && checkOrdOpt (ordRowGet_22 14) ordSrc718 && checkOrdOpt (ordRowGet_22 15) ordSrc719 && checkOrdOpt (ordRowGet_22 16) ordSrc720 && checkOrdOpt (ordRowGet_22 17) ordSrc721 && checkOrdOpt (ordRowGet_22 18) ordSrc722 && checkOrdOpt (ordRowGet_22 19) ordSrc723 && checkOrdOpt (ordRowGet_22 20) ordSrc724 && checkOrdOpt (ordRowGet_22 21) ordSrc725 && checkOrdOpt (ordRowGet_22 22) ordSrc726 && checkOrdOpt (ordRowGet_22 23) ordSrc727 && checkOrdOpt (ordRowGet_22 24) ordSrc728 && checkOrdOpt (ordRowGet_22 25) ordSrc729 && checkOrdOpt (ordRowGet_22 26) ordSrc730 && checkOrdOpt (ordRowGet_22 27) ordSrc731 && checkOrdOpt (ordRowGet_22 28) ordSrc732 && checkOrdOpt (ordRowGet_22 29) ordSrc733 && checkOrdOpt (ordRowGet_22 30) ordSrc734 && checkOrdOpt (ordRowGet_22 31) ordSrc735) = true := by decide +kernel
public theorem ordRowGet_22_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_22 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_22_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 0) ordSrc704 ordSrc704_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 1) ordSrc705 ordSrc705_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 2) ordSrc706 ordSrc706_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 3) ordSrc707 ordSrc707_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 4) ordSrc708 ordSrc708_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 5) ordSrc709 ordSrc709_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 6) ordSrc710 ordSrc710_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 7) ordSrc711 ordSrc711_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 8) ordSrc712 ordSrc712_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 9) ordSrc713 ordSrc713_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 10) ordSrc714 ordSrc714_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 11) ordSrc715 ordSrc715_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 12) ordSrc716 ordSrc716_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 13) ordSrc717 ordSrc717_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 14) ordSrc718 ordSrc718_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 15) ordSrc719 ordSrc719_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 16) ordSrc720 ordSrc720_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 17) ordSrc721 ordSrc721_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 18) ordSrc722 ordSrc722_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 19) ordSrc723 ordSrc723_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 20) ordSrc724 ordSrc724_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 21) ordSrc725 ordSrc725_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 22) ordSrc726 ordSrc726_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 23) ordSrc727 ordSrc727_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 24) ordSrc728 ordSrc728_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 25) ordSrc729 ordSrc729_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 26) ordSrc730 ordSrc730_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 27) ordSrc731 ordSrc731_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 28) ordSrc732 ordSrc732_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 29) ordSrc733 ordSrc733_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 30) ordSrc734 ordSrc734_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_22 31) ordSrc735 ordSrc735_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_23_ok : (checkOrdOpt (ordRowGet_23 0) ordSrc736 && checkOrdOpt (ordRowGet_23 1) ordSrc737 && checkOrdOpt (ordRowGet_23 2) ordSrc738 && checkOrdOpt (ordRowGet_23 3) ordSrc739 && checkOrdOpt (ordRowGet_23 4) ordSrc740 && checkOrdOpt (ordRowGet_23 5) ordSrc741 && checkOrdOpt (ordRowGet_23 6) ordSrc742 && checkOrdOpt (ordRowGet_23 7) ordSrc743 && checkOrdOpt (ordRowGet_23 8) ordSrc744 && checkOrdOpt (ordRowGet_23 9) ordSrc745 && checkOrdOpt (ordRowGet_23 10) ordSrc746 && checkOrdOpt (ordRowGet_23 11) ordSrc747 && checkOrdOpt (ordRowGet_23 12) ordSrc748 && checkOrdOpt (ordRowGet_23 13) ordSrc749 && checkOrdOpt (ordRowGet_23 14) ordSrc750 && checkOrdOpt (ordRowGet_23 15) ordSrc751 && checkOrdOpt (ordRowGet_23 16) ordSrc752 && checkOrdOpt (ordRowGet_23 17) ordSrc753 && checkOrdOpt (ordRowGet_23 18) ordSrc754 && checkOrdOpt (ordRowGet_23 19) ordSrc755 && checkOrdOpt (ordRowGet_23 20) ordSrc756 && checkOrdOpt (ordRowGet_23 21) ordSrc757 && checkOrdOpt (ordRowGet_23 22) ordSrc758 && checkOrdOpt (ordRowGet_23 23) ordSrc759 && checkOrdOpt (ordRowGet_23 24) ordSrc760 && checkOrdOpt (ordRowGet_23 25) ordSrc761 && checkOrdOpt (ordRowGet_23 26) ordSrc762 && checkOrdOpt (ordRowGet_23 27) ordSrc763 && checkOrdOpt (ordRowGet_23 28) ordSrc764 && checkOrdOpt (ordRowGet_23 29) ordSrc765 && checkOrdOpt (ordRowGet_23 30) ordSrc766 && checkOrdOpt (ordRowGet_23 31) ordSrc767) = true := by decide +kernel
public theorem ordRowGet_23_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_23 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_23_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 0) ordSrc736 ordSrc736_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 1) ordSrc737 ordSrc737_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 2) ordSrc738 ordSrc738_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 3) ordSrc739 ordSrc739_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 4) ordSrc740 ordSrc740_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 5) ordSrc741 ordSrc741_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 6) ordSrc742 ordSrc742_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 7) ordSrc743 ordSrc743_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 8) ordSrc744 ordSrc744_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 9) ordSrc745 ordSrc745_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 10) ordSrc746 ordSrc746_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 11) ordSrc747 ordSrc747_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 12) ordSrc748 ordSrc748_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 13) ordSrc749 ordSrc749_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 14) ordSrc750 ordSrc750_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 15) ordSrc751 ordSrc751_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 16) ordSrc752 ordSrc752_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 17) ordSrc753 ordSrc753_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 18) ordSrc754 ordSrc754_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 19) ordSrc755 ordSrc755_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 20) ordSrc756 ordSrc756_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 21) ordSrc757 ordSrc757_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 22) ordSrc758 ordSrc758_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 23) ordSrc759 ordSrc759_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 24) ordSrc760 ordSrc760_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 25) ordSrc761 ordSrc761_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 26) ordSrc762 ordSrc762_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 27) ordSrc763 ordSrc763_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 28) ordSrc764 ordSrc764_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 29) ordSrc765 ordSrc765_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 30) ordSrc766 ordSrc766_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_23 31) ordSrc767 ordSrc767_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_24_ok : (checkOrdOpt (ordRowGet_24 0) ordSrc768 && checkOrdOpt (ordRowGet_24 1) ordSrc769 && checkOrdOpt (ordRowGet_24 2) ordSrc770 && checkOrdOpt (ordRowGet_24 3) ordSrc771 && checkOrdOpt (ordRowGet_24 4) ordSrc772 && checkOrdOpt (ordRowGet_24 5) ordSrc773 && checkOrdOpt (ordRowGet_24 6) ordSrc774 && checkOrdOpt (ordRowGet_24 7) ordSrc775 && checkOrdOpt (ordRowGet_24 8) ordSrc776 && checkOrdOpt (ordRowGet_24 9) ordSrc777 && checkOrdOpt (ordRowGet_24 10) ordSrc778 && checkOrdOpt (ordRowGet_24 11) ordSrc779 && checkOrdOpt (ordRowGet_24 12) ordSrc780 && checkOrdOpt (ordRowGet_24 13) ordSrc781 && checkOrdOpt (ordRowGet_24 14) ordSrc782 && checkOrdOpt (ordRowGet_24 15) ordSrc783 && checkOrdOpt (ordRowGet_24 16) ordSrc784 && checkOrdOpt (ordRowGet_24 17) ordSrc785 && checkOrdOpt (ordRowGet_24 18) ordSrc786 && checkOrdOpt (ordRowGet_24 19) ordSrc787 && checkOrdOpt (ordRowGet_24 20) ordSrc788 && checkOrdOpt (ordRowGet_24 21) ordSrc789 && checkOrdOpt (ordRowGet_24 22) ordSrc790 && checkOrdOpt (ordRowGet_24 23) ordSrc791 && checkOrdOpt (ordRowGet_24 24) ordSrc792 && checkOrdOpt (ordRowGet_24 25) ordSrc793 && checkOrdOpt (ordRowGet_24 26) ordSrc794 && checkOrdOpt (ordRowGet_24 27) ordSrc795 && checkOrdOpt (ordRowGet_24 28) ordSrc796 && checkOrdOpt (ordRowGet_24 29) ordSrc797 && checkOrdOpt (ordRowGet_24 30) ordSrc798 && checkOrdOpt (ordRowGet_24 31) ordSrc799) = true := by decide +kernel
public theorem ordRowGet_24_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_24 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_24_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 0) ordSrc768 ordSrc768_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 1) ordSrc769 ordSrc769_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 2) ordSrc770 ordSrc770_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 3) ordSrc771 ordSrc771_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 4) ordSrc772 ordSrc772_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 5) ordSrc773 ordSrc773_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 6) ordSrc774 ordSrc774_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 7) ordSrc775 ordSrc775_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 8) ordSrc776 ordSrc776_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 9) ordSrc777 ordSrc777_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 10) ordSrc778 ordSrc778_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 11) ordSrc779 ordSrc779_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 12) ordSrc780 ordSrc780_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 13) ordSrc781 ordSrc781_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 14) ordSrc782 ordSrc782_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 15) ordSrc783 ordSrc783_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 16) ordSrc784 ordSrc784_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 17) ordSrc785 ordSrc785_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 18) ordSrc786 ordSrc786_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 19) ordSrc787 ordSrc787_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 20) ordSrc788 ordSrc788_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 21) ordSrc789 ordSrc789_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 22) ordSrc790 ordSrc790_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 23) ordSrc791 ordSrc791_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 24) ordSrc792 ordSrc792_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 25) ordSrc793 ordSrc793_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 26) ordSrc794 ordSrc794_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 27) ordSrc795 ordSrc795_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 28) ordSrc796 ordSrc796_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 29) ordSrc797 ordSrc797_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 30) ordSrc798 ordSrc798_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_24 31) ordSrc799 ordSrc799_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_25_ok : (checkOrdOpt (ordRowGet_25 0) ordSrc800 && checkOrdOpt (ordRowGet_25 1) ordSrc801 && checkOrdOpt (ordRowGet_25 2) ordSrc802 && checkOrdOpt (ordRowGet_25 3) ordSrc803 && checkOrdOpt (ordRowGet_25 4) ordSrc804 && checkOrdOpt (ordRowGet_25 5) ordSrc805 && checkOrdOpt (ordRowGet_25 6) ordSrc806 && checkOrdOpt (ordRowGet_25 7) ordSrc807 && checkOrdOpt (ordRowGet_25 8) ordSrc808 && checkOrdOpt (ordRowGet_25 9) ordSrc809 && checkOrdOpt (ordRowGet_25 10) ordSrc810 && checkOrdOpt (ordRowGet_25 11) ordSrc811 && checkOrdOpt (ordRowGet_25 12) ordSrc812 && checkOrdOpt (ordRowGet_25 13) ordSrc813 && checkOrdOpt (ordRowGet_25 14) ordSrc814 && checkOrdOpt (ordRowGet_25 15) ordSrc815 && checkOrdOpt (ordRowGet_25 16) ordSrc816 && checkOrdOpt (ordRowGet_25 17) ordSrc817 && checkOrdOpt (ordRowGet_25 18) ordSrc818 && checkOrdOpt (ordRowGet_25 19) ordSrc819 && checkOrdOpt (ordRowGet_25 20) ordSrc820 && checkOrdOpt (ordRowGet_25 21) ordSrc821 && checkOrdOpt (ordRowGet_25 22) ordSrc822 && checkOrdOpt (ordRowGet_25 23) ordSrc823 && checkOrdOpt (ordRowGet_25 24) ordSrc824 && checkOrdOpt (ordRowGet_25 25) ordSrc825 && checkOrdOpt (ordRowGet_25 26) ordSrc826 && checkOrdOpt (ordRowGet_25 27) ordSrc827 && checkOrdOpt (ordRowGet_25 28) ordSrc828 && checkOrdOpt (ordRowGet_25 29) ordSrc829 && checkOrdOpt (ordRowGet_25 30) ordSrc830 && checkOrdOpt (ordRowGet_25 31) ordSrc831) = true := by decide +kernel
public theorem ordRowGet_25_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_25 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_25_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 0) ordSrc800 ordSrc800_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 1) ordSrc801 ordSrc801_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 2) ordSrc802 ordSrc802_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 3) ordSrc803 ordSrc803_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 4) ordSrc804 ordSrc804_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 5) ordSrc805 ordSrc805_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 6) ordSrc806 ordSrc806_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 7) ordSrc807 ordSrc807_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 8) ordSrc808 ordSrc808_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 9) ordSrc809 ordSrc809_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 10) ordSrc810 ordSrc810_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 11) ordSrc811 ordSrc811_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 12) ordSrc812 ordSrc812_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 13) ordSrc813 ordSrc813_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 14) ordSrc814 ordSrc814_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 15) ordSrc815 ordSrc815_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 16) ordSrc816 ordSrc816_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 17) ordSrc817 ordSrc817_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 18) ordSrc818 ordSrc818_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 19) ordSrc819 ordSrc819_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 20) ordSrc820 ordSrc820_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 21) ordSrc821 ordSrc821_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 22) ordSrc822 ordSrc822_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 23) ordSrc823 ordSrc823_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 24) ordSrc824 ordSrc824_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 25) ordSrc825 ordSrc825_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 26) ordSrc826 ordSrc826_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 27) ordSrc827 ordSrc827_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 28) ordSrc828 ordSrc828_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 29) ordSrc829 ordSrc829_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 30) ordSrc830 ordSrc830_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_25 31) ordSrc831 ordSrc831_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_26_ok : (checkOrdOpt (ordRowGet_26 0) ordSrc832 && checkOrdOpt (ordRowGet_26 1) ordSrc833 && checkOrdOpt (ordRowGet_26 2) ordSrc834 && checkOrdOpt (ordRowGet_26 3) ordSrc835 && checkOrdOpt (ordRowGet_26 4) ordSrc836 && checkOrdOpt (ordRowGet_26 5) ordSrc837 && checkOrdOpt (ordRowGet_26 6) ordSrc838 && checkOrdOpt (ordRowGet_26 7) ordSrc839 && checkOrdOpt (ordRowGet_26 8) ordSrc840 && checkOrdOpt (ordRowGet_26 9) ordSrc841 && checkOrdOpt (ordRowGet_26 10) ordSrc842 && checkOrdOpt (ordRowGet_26 11) ordSrc843 && checkOrdOpt (ordRowGet_26 12) ordSrc844 && checkOrdOpt (ordRowGet_26 13) ordSrc845 && checkOrdOpt (ordRowGet_26 14) ordSrc846 && checkOrdOpt (ordRowGet_26 15) ordSrc847 && checkOrdOpt (ordRowGet_26 16) ordSrc848 && checkOrdOpt (ordRowGet_26 17) ordSrc849 && checkOrdOpt (ordRowGet_26 18) ordSrc850 && checkOrdOpt (ordRowGet_26 19) ordSrc851 && checkOrdOpt (ordRowGet_26 20) ordSrc852 && checkOrdOpt (ordRowGet_26 21) ordSrc853 && checkOrdOpt (ordRowGet_26 22) ordSrc854 && checkOrdOpt (ordRowGet_26 23) ordSrc855 && checkOrdOpt (ordRowGet_26 24) ordSrc856 && checkOrdOpt (ordRowGet_26 25) ordSrc857 && checkOrdOpt (ordRowGet_26 26) ordSrc858 && checkOrdOpt (ordRowGet_26 27) ordSrc859 && checkOrdOpt (ordRowGet_26 28) ordSrc860 && checkOrdOpt (ordRowGet_26 29) ordSrc861 && checkOrdOpt (ordRowGet_26 30) ordSrc862 && checkOrdOpt (ordRowGet_26 31) ordSrc863) = true := by decide +kernel
public theorem ordRowGet_26_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_26 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_26_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 0) ordSrc832 ordSrc832_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 1) ordSrc833 ordSrc833_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 2) ordSrc834 ordSrc834_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 3) ordSrc835 ordSrc835_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 4) ordSrc836 ordSrc836_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 5) ordSrc837 ordSrc837_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 6) ordSrc838 ordSrc838_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 7) ordSrc839 ordSrc839_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 8) ordSrc840 ordSrc840_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 9) ordSrc841 ordSrc841_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 10) ordSrc842 ordSrc842_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 11) ordSrc843 ordSrc843_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 12) ordSrc844 ordSrc844_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 13) ordSrc845 ordSrc845_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 14) ordSrc846 ordSrc846_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 15) ordSrc847 ordSrc847_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 16) ordSrc848 ordSrc848_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 17) ordSrc849 ordSrc849_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 18) ordSrc850 ordSrc850_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 19) ordSrc851 ordSrc851_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 20) ordSrc852 ordSrc852_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 21) ordSrc853 ordSrc853_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 22) ordSrc854 ordSrc854_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 23) ordSrc855 ordSrc855_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 24) ordSrc856 ordSrc856_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 25) ordSrc857 ordSrc857_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 26) ordSrc858 ordSrc858_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 27) ordSrc859 ordSrc859_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 28) ordSrc860 ordSrc860_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 29) ordSrc861 ordSrc861_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 30) ordSrc862 ordSrc862_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_26 31) ordSrc863 ordSrc863_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_27_ok : (checkOrdOpt (ordRowGet_27 0) ordSrc864 && checkOrdOpt (ordRowGet_27 1) ordSrc865 && checkOrdOpt (ordRowGet_27 2) ordSrc866 && checkOrdOpt (ordRowGet_27 3) ordSrc867 && checkOrdOpt (ordRowGet_27 4) ordSrc868 && checkOrdOpt (ordRowGet_27 5) ordSrc869 && checkOrdOpt (ordRowGet_27 6) ordSrc870 && checkOrdOpt (ordRowGet_27 7) ordSrc871 && checkOrdOpt (ordRowGet_27 8) ordSrc872 && checkOrdOpt (ordRowGet_27 9) ordSrc873 && checkOrdOpt (ordRowGet_27 10) ordSrc874 && checkOrdOpt (ordRowGet_27 11) ordSrc875 && checkOrdOpt (ordRowGet_27 12) ordSrc876 && checkOrdOpt (ordRowGet_27 13) ordSrc877 && checkOrdOpt (ordRowGet_27 14) ordSrc878 && checkOrdOpt (ordRowGet_27 15) ordSrc879 && checkOrdOpt (ordRowGet_27 16) ordSrc880 && checkOrdOpt (ordRowGet_27 17) ordSrc881 && checkOrdOpt (ordRowGet_27 18) ordSrc882 && checkOrdOpt (ordRowGet_27 19) ordSrc883 && checkOrdOpt (ordRowGet_27 20) ordSrc884 && checkOrdOpt (ordRowGet_27 21) ordSrc885 && checkOrdOpt (ordRowGet_27 22) ordSrc886 && checkOrdOpt (ordRowGet_27 23) ordSrc887 && checkOrdOpt (ordRowGet_27 24) ordSrc888 && checkOrdOpt (ordRowGet_27 25) ordSrc889 && checkOrdOpt (ordRowGet_27 26) ordSrc890 && checkOrdOpt (ordRowGet_27 27) ordSrc891 && checkOrdOpt (ordRowGet_27 28) ordSrc892 && checkOrdOpt (ordRowGet_27 29) ordSrc893 && checkOrdOpt (ordRowGet_27 30) ordSrc894 && checkOrdOpt (ordRowGet_27 31) ordSrc895) = true := by decide +kernel
public theorem ordRowGet_27_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_27 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_27_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 0) ordSrc864 ordSrc864_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 1) ordSrc865 ordSrc865_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 2) ordSrc866 ordSrc866_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 3) ordSrc867 ordSrc867_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 4) ordSrc868 ordSrc868_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 5) ordSrc869 ordSrc869_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 6) ordSrc870 ordSrc870_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 7) ordSrc871 ordSrc871_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 8) ordSrc872 ordSrc872_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 9) ordSrc873 ordSrc873_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 10) ordSrc874 ordSrc874_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 11) ordSrc875 ordSrc875_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 12) ordSrc876 ordSrc876_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 13) ordSrc877 ordSrc877_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 14) ordSrc878 ordSrc878_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 15) ordSrc879 ordSrc879_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 16) ordSrc880 ordSrc880_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 17) ordSrc881 ordSrc881_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 18) ordSrc882 ordSrc882_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 19) ordSrc883 ordSrc883_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 20) ordSrc884 ordSrc884_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 21) ordSrc885 ordSrc885_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 22) ordSrc886 ordSrc886_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 23) ordSrc887 ordSrc887_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 24) ordSrc888 ordSrc888_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 25) ordSrc889 ordSrc889_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 26) ordSrc890 ordSrc890_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 27) ordSrc891 ordSrc891_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 28) ordSrc892 ordSrc892_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 29) ordSrc893 ordSrc893_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 30) ordSrc894 ordSrc894_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_27 31) ordSrc895 ordSrc895_ok hall.2 c h
  | _ + 32, h => cases h

end MartonPFR.CertInner
