module

public import MartonPFR.CertInner.CompiledLib
import MartonPFR.CertInner.OrdSources100
import MartonPFR.CertInner.OrdSources101
import MartonPFR.CertInner.OrdSources102
import MartonPFR.CertInner.OrdSources103
import MartonPFR.CertInner.OrdSources104
import MartonPFR.CertInner.OrdSources105
import MartonPFR.CertInner.OrdSources106
import MartonPFR.CertInner.OrdSources107
import MartonPFR.CertInner.OrdSources89
import MartonPFR.CertInner.OrdSources90
import MartonPFR.CertInner.OrdSources91
import MartonPFR.CertInner.OrdSources92
import MartonPFR.CertInner.OrdSources93
import MartonPFR.CertInner.OrdSources94
import MartonPFR.CertInner.OrdSources95
import MartonPFR.CertInner.OrdSources96
import MartonPFR.CertInner.OrdSources97
import MartonPFR.CertInner.OrdSources98
import MartonPFR.CertInner.OrdSources99
import MartonPFR.CertInner.CompiledProof0

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

private theorem ordChunk_28_ok : (checkOrdOpt (ordRowGet_28 0) ordSrc896 && checkOrdOpt (ordRowGet_28 1) ordSrc897 && checkOrdOpt (ordRowGet_28 2) ordSrc898 && checkOrdOpt (ordRowGet_28 3) ordSrc899 && checkOrdOpt (ordRowGet_28 4) ordSrc900 && checkOrdOpt (ordRowGet_28 5) ordSrc901 && checkOrdOpt (ordRowGet_28 6) ordSrc902 && checkOrdOpt (ordRowGet_28 7) ordSrc903 && checkOrdOpt (ordRowGet_28 8) ordSrc904 && checkOrdOpt (ordRowGet_28 9) ordSrc905 && checkOrdOpt (ordRowGet_28 10) ordSrc906 && checkOrdOpt (ordRowGet_28 11) ordSrc907 && checkOrdOpt (ordRowGet_28 12) ordSrc908 && checkOrdOpt (ordRowGet_28 13) ordSrc909 && checkOrdOpt (ordRowGet_28 14) ordSrc910 && checkOrdOpt (ordRowGet_28 15) ordSrc911 && checkOrdOpt (ordRowGet_28 16) ordSrc912 && checkOrdOpt (ordRowGet_28 17) ordSrc913 && checkOrdOpt (ordRowGet_28 18) ordSrc914 && checkOrdOpt (ordRowGet_28 19) ordSrc915 && checkOrdOpt (ordRowGet_28 20) ordSrc916 && checkOrdOpt (ordRowGet_28 21) ordSrc917 && checkOrdOpt (ordRowGet_28 22) ordSrc918 && checkOrdOpt (ordRowGet_28 23) ordSrc919 && checkOrdOpt (ordRowGet_28 24) ordSrc920 && checkOrdOpt (ordRowGet_28 25) ordSrc921 && checkOrdOpt (ordRowGet_28 26) ordSrc922 && checkOrdOpt (ordRowGet_28 27) ordSrc923 && checkOrdOpt (ordRowGet_28 28) ordSrc924 && checkOrdOpt (ordRowGet_28 29) ordSrc925 && checkOrdOpt (ordRowGet_28 30) ordSrc926 && checkOrdOpt (ordRowGet_28 31) ordSrc927) = true := by decide +kernel
public theorem ordRowGet_28_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_28 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_28_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 0) ordSrc896 ordSrc896_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 1) ordSrc897 ordSrc897_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 2) ordSrc898 ordSrc898_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 3) ordSrc899 ordSrc899_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 4) ordSrc900 ordSrc900_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 5) ordSrc901 ordSrc901_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 6) ordSrc902 ordSrc902_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 7) ordSrc903 ordSrc903_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 8) ordSrc904 ordSrc904_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 9) ordSrc905 ordSrc905_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 10) ordSrc906 ordSrc906_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 11) ordSrc907 ordSrc907_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 12) ordSrc908 ordSrc908_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 13) ordSrc909 ordSrc909_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 14) ordSrc910 ordSrc910_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 15) ordSrc911 ordSrc911_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 16) ordSrc912 ordSrc912_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 17) ordSrc913 ordSrc913_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 18) ordSrc914 ordSrc914_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 19) ordSrc915 ordSrc915_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 20) ordSrc916 ordSrc916_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 21) ordSrc917 ordSrc917_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 22) ordSrc918 ordSrc918_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 23) ordSrc919 ordSrc919_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 24) ordSrc920 ordSrc920_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 25) ordSrc921 ordSrc921_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 26) ordSrc922 ordSrc922_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 27) ordSrc923 ordSrc923_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 28) ordSrc924 ordSrc924_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 29) ordSrc925 ordSrc925_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 30) ordSrc926 ordSrc926_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_28 31) ordSrc927 ordSrc927_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_29_ok : (checkOrdOpt (ordRowGet_29 0) ordSrc928 && checkOrdOpt (ordRowGet_29 1) ordSrc929 && checkOrdOpt (ordRowGet_29 2) ordSrc930 && checkOrdOpt (ordRowGet_29 3) ordSrc931 && checkOrdOpt (ordRowGet_29 4) ordSrc932 && checkOrdOpt (ordRowGet_29 5) ordSrc933 && checkOrdOpt (ordRowGet_29 6) ordSrc934 && checkOrdOpt (ordRowGet_29 7) ordSrc935 && checkOrdOpt (ordRowGet_29 8) ordSrc936 && checkOrdOpt (ordRowGet_29 9) ordSrc937 && checkOrdOpt (ordRowGet_29 10) ordSrc938 && checkOrdOpt (ordRowGet_29 11) ordSrc939 && checkOrdOpt (ordRowGet_29 12) ordSrc940 && checkOrdOpt (ordRowGet_29 13) ordSrc941 && checkOrdOpt (ordRowGet_29 14) ordSrc942 && checkOrdOpt (ordRowGet_29 15) ordSrc943 && checkOrdOpt (ordRowGet_29 16) ordSrc944 && checkOrdOpt (ordRowGet_29 17) ordSrc945 && checkOrdOpt (ordRowGet_29 18) ordSrc946 && checkOrdOpt (ordRowGet_29 19) ordSrc947 && checkOrdOpt (ordRowGet_29 20) ordSrc948 && checkOrdOpt (ordRowGet_29 21) ordSrc949 && checkOrdOpt (ordRowGet_29 22) ordSrc950 && checkOrdOpt (ordRowGet_29 23) ordSrc951 && checkOrdOpt (ordRowGet_29 24) ordSrc952 && checkOrdOpt (ordRowGet_29 25) ordSrc953 && checkOrdOpt (ordRowGet_29 26) ordSrc954 && checkOrdOpt (ordRowGet_29 27) ordSrc955 && checkOrdOpt (ordRowGet_29 28) ordSrc956 && checkOrdOpt (ordRowGet_29 29) ordSrc957 && checkOrdOpt (ordRowGet_29 30) ordSrc958 && checkOrdOpt (ordRowGet_29 31) ordSrc959) = true := by decide +kernel
public theorem ordRowGet_29_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_29 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_29_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 0) ordSrc928 ordSrc928_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 1) ordSrc929 ordSrc929_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 2) ordSrc930 ordSrc930_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 3) ordSrc931 ordSrc931_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 4) ordSrc932 ordSrc932_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 5) ordSrc933 ordSrc933_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 6) ordSrc934 ordSrc934_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 7) ordSrc935 ordSrc935_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 8) ordSrc936 ordSrc936_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 9) ordSrc937 ordSrc937_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 10) ordSrc938 ordSrc938_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 11) ordSrc939 ordSrc939_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 12) ordSrc940 ordSrc940_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 13) ordSrc941 ordSrc941_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 14) ordSrc942 ordSrc942_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 15) ordSrc943 ordSrc943_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 16) ordSrc944 ordSrc944_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 17) ordSrc945 ordSrc945_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 18) ordSrc946 ordSrc946_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 19) ordSrc947 ordSrc947_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 20) ordSrc948 ordSrc948_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 21) ordSrc949 ordSrc949_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 22) ordSrc950 ordSrc950_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 23) ordSrc951 ordSrc951_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 24) ordSrc952 ordSrc952_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 25) ordSrc953 ordSrc953_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 26) ordSrc954 ordSrc954_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 27) ordSrc955 ordSrc955_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 28) ordSrc956 ordSrc956_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 29) ordSrc957 ordSrc957_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 30) ordSrc958 ordSrc958_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_29 31) ordSrc959 ordSrc959_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_30_ok : (checkOrdOpt (ordRowGet_30 0) ordSrc960 && checkOrdOpt (ordRowGet_30 1) ordSrc961 && checkOrdOpt (ordRowGet_30 2) ordSrc962 && checkOrdOpt (ordRowGet_30 3) ordSrc963 && checkOrdOpt (ordRowGet_30 4) ordSrc964 && checkOrdOpt (ordRowGet_30 5) ordSrc965 && checkOrdOpt (ordRowGet_30 6) ordSrc966 && checkOrdOpt (ordRowGet_30 7) ordSrc967 && checkOrdOpt (ordRowGet_30 8) ordSrc968 && checkOrdOpt (ordRowGet_30 9) ordSrc969 && checkOrdOpt (ordRowGet_30 10) ordSrc970 && checkOrdOpt (ordRowGet_30 11) ordSrc971 && checkOrdOpt (ordRowGet_30 12) ordSrc972 && checkOrdOpt (ordRowGet_30 13) ordSrc973 && checkOrdOpt (ordRowGet_30 14) ordSrc974 && checkOrdOpt (ordRowGet_30 15) ordSrc975 && checkOrdOpt (ordRowGet_30 16) ordSrc976 && checkOrdOpt (ordRowGet_30 17) ordSrc977 && checkOrdOpt (ordRowGet_30 18) ordSrc978 && checkOrdOpt (ordRowGet_30 19) ordSrc979 && checkOrdOpt (ordRowGet_30 20) ordSrc980 && checkOrdOpt (ordRowGet_30 21) ordSrc981 && checkOrdOpt (ordRowGet_30 22) ordSrc982 && checkOrdOpt (ordRowGet_30 23) ordSrc983 && checkOrdOpt (ordRowGet_30 24) ordSrc984 && checkOrdOpt (ordRowGet_30 25) ordSrc985 && checkOrdOpt (ordRowGet_30 26) ordSrc986 && checkOrdOpt (ordRowGet_30 27) ordSrc987 && checkOrdOpt (ordRowGet_30 28) ordSrc988 && checkOrdOpt (ordRowGet_30 29) ordSrc989 && checkOrdOpt (ordRowGet_30 30) ordSrc990 && checkOrdOpt (ordRowGet_30 31) ordSrc991) = true := by decide +kernel
public theorem ordRowGet_30_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_30 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_30_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 0) ordSrc960 ordSrc960_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 1) ordSrc961 ordSrc961_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 2) ordSrc962 ordSrc962_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 3) ordSrc963 ordSrc963_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 4) ordSrc964 ordSrc964_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 5) ordSrc965 ordSrc965_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 6) ordSrc966 ordSrc966_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 7) ordSrc967 ordSrc967_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 8) ordSrc968 ordSrc968_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 9) ordSrc969 ordSrc969_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 10) ordSrc970 ordSrc970_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 11) ordSrc971 ordSrc971_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 12) ordSrc972 ordSrc972_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 13) ordSrc973 ordSrc973_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 14) ordSrc974 ordSrc974_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 15) ordSrc975 ordSrc975_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 16) ordSrc976 ordSrc976_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 17) ordSrc977 ordSrc977_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 18) ordSrc978 ordSrc978_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 19) ordSrc979 ordSrc979_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 20) ordSrc980 ordSrc980_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 21) ordSrc981 ordSrc981_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 22) ordSrc982 ordSrc982_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 23) ordSrc983 ordSrc983_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 24) ordSrc984 ordSrc984_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 25) ordSrc985 ordSrc985_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 26) ordSrc986 ordSrc986_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 27) ordSrc987 ordSrc987_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 28) ordSrc988 ordSrc988_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 29) ordSrc989 ordSrc989_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 30) ordSrc990 ordSrc990_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_30 31) ordSrc991 ordSrc991_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_31_ok : (checkOrdOpt (ordRowGet_31 0) ordSrc992 && checkOrdOpt (ordRowGet_31 1) ordSrc993 && checkOrdOpt (ordRowGet_31 2) ordSrc994 && checkOrdOpt (ordRowGet_31 3) ordSrc995 && checkOrdOpt (ordRowGet_31 4) ordSrc996 && checkOrdOpt (ordRowGet_31 5) ordSrc997 && checkOrdOpt (ordRowGet_31 6) ordSrc998 && checkOrdOpt (ordRowGet_31 7) ordSrc999 && checkOrdOpt (ordRowGet_31 8) ordSrc1000 && checkOrdOpt (ordRowGet_31 9) ordSrc1001 && checkOrdOpt (ordRowGet_31 10) ordSrc1002 && checkOrdOpt (ordRowGet_31 11) ordSrc1003 && checkOrdOpt (ordRowGet_31 12) ordSrc1004 && checkOrdOpt (ordRowGet_31 13) ordSrc1005 && checkOrdOpt (ordRowGet_31 14) ordSrc1006 && checkOrdOpt (ordRowGet_31 15) ordSrc1007 && checkOrdOpt (ordRowGet_31 16) ordSrc1008 && checkOrdOpt (ordRowGet_31 17) ordSrc1009 && checkOrdOpt (ordRowGet_31 18) ordSrc1010 && checkOrdOpt (ordRowGet_31 19) ordSrc1011 && checkOrdOpt (ordRowGet_31 20) ordSrc1012 && checkOrdOpt (ordRowGet_31 21) ordSrc1013 && checkOrdOpt (ordRowGet_31 22) ordSrc1014 && checkOrdOpt (ordRowGet_31 23) ordSrc1015 && checkOrdOpt (ordRowGet_31 24) ordSrc1016 && checkOrdOpt (ordRowGet_31 25) ordSrc1017 && checkOrdOpt (ordRowGet_31 26) ordSrc1018 && checkOrdOpt (ordRowGet_31 27) ordSrc1019 && checkOrdOpt (ordRowGet_31 28) ordSrc1020 && checkOrdOpt (ordRowGet_31 29) ordSrc1021 && checkOrdOpt (ordRowGet_31 30) ordSrc1022 && checkOrdOpt (ordRowGet_31 31) ordSrc1023) = true := by decide +kernel
public theorem ordRowGet_31_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_31 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_31_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 0) ordSrc992 ordSrc992_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 1) ordSrc993 ordSrc993_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 2) ordSrc994 ordSrc994_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 3) ordSrc995 ordSrc995_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 4) ordSrc996 ordSrc996_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 5) ordSrc997 ordSrc997_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 6) ordSrc998 ordSrc998_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 7) ordSrc999 ordSrc999_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 8) ordSrc1000 ordSrc1000_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 9) ordSrc1001 ordSrc1001_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 10) ordSrc1002 ordSrc1002_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 11) ordSrc1003 ordSrc1003_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 12) ordSrc1004 ordSrc1004_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 13) ordSrc1005 ordSrc1005_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 14) ordSrc1006 ordSrc1006_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 15) ordSrc1007 ordSrc1007_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 16) ordSrc1008 ordSrc1008_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 17) ordSrc1009 ordSrc1009_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 18) ordSrc1010 ordSrc1010_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 19) ordSrc1011 ordSrc1011_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 20) ordSrc1012 ordSrc1012_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 21) ordSrc1013 ordSrc1013_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 22) ordSrc1014 ordSrc1014_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 23) ordSrc1015 ordSrc1015_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 24) ordSrc1016 ordSrc1016_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 25) ordSrc1017 ordSrc1017_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 26) ordSrc1018 ordSrc1018_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 27) ordSrc1019 ordSrc1019_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 28) ordSrc1020 ordSrc1020_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 29) ordSrc1021 ordSrc1021_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 30) ordSrc1022 ordSrc1022_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_31 31) ordSrc1023 ordSrc1023_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_32_ok : (checkOrdOpt (ordRowGet_32 0) ordSrc1024 && checkOrdOpt (ordRowGet_32 1) ordSrc1025 && checkOrdOpt (ordRowGet_32 2) ordSrc1026 && checkOrdOpt (ordRowGet_32 3) ordSrc1027 && checkOrdOpt (ordRowGet_32 4) ordSrc1028 && checkOrdOpt (ordRowGet_32 5) ordSrc1029 && checkOrdOpt (ordRowGet_32 6) ordSrc1030 && checkOrdOpt (ordRowGet_32 7) ordSrc1031 && checkOrdOpt (ordRowGet_32 8) ordSrc1032 && checkOrdOpt (ordRowGet_32 9) ordSrc1033 && checkOrdOpt (ordRowGet_32 10) ordSrc1034 && checkOrdOpt (ordRowGet_32 11) ordSrc1035 && checkOrdOpt (ordRowGet_32 12) ordSrc1036 && checkOrdOpt (ordRowGet_32 13) ordSrc1037 && checkOrdOpt (ordRowGet_32 14) ordSrc1038 && checkOrdOpt (ordRowGet_32 15) ordSrc1039 && checkOrdOpt (ordRowGet_32 16) ordSrc1040 && checkOrdOpt (ordRowGet_32 17) ordSrc1041 && checkOrdOpt (ordRowGet_32 18) ordSrc1042 && checkOrdOpt (ordRowGet_32 19) ordSrc1043 && checkOrdOpt (ordRowGet_32 20) ordSrc1044 && checkOrdOpt (ordRowGet_32 21) ordSrc1045 && checkOrdOpt (ordRowGet_32 22) ordSrc1046 && checkOrdOpt (ordRowGet_32 23) ordSrc1047 && checkOrdOpt (ordRowGet_32 24) ordSrc1048 && checkOrdOpt (ordRowGet_32 25) ordSrc1049 && checkOrdOpt (ordRowGet_32 26) ordSrc1050 && checkOrdOpt (ordRowGet_32 27) ordSrc1051 && checkOrdOpt (ordRowGet_32 28) ordSrc1052 && checkOrdOpt (ordRowGet_32 29) ordSrc1053 && checkOrdOpt (ordRowGet_32 30) ordSrc1054 && checkOrdOpt (ordRowGet_32 31) ordSrc1055) = true := by decide +kernel
public theorem ordRowGet_32_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_32 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_32_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 0) ordSrc1024 ordSrc1024_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 1) ordSrc1025 ordSrc1025_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 2) ordSrc1026 ordSrc1026_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 3) ordSrc1027 ordSrc1027_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 4) ordSrc1028 ordSrc1028_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 5) ordSrc1029 ordSrc1029_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 6) ordSrc1030 ordSrc1030_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 7) ordSrc1031 ordSrc1031_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 8) ordSrc1032 ordSrc1032_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 9) ordSrc1033 ordSrc1033_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 10) ordSrc1034 ordSrc1034_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 11) ordSrc1035 ordSrc1035_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 12) ordSrc1036 ordSrc1036_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 13) ordSrc1037 ordSrc1037_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 14) ordSrc1038 ordSrc1038_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 15, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 15) ordSrc1039 ordSrc1039_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 16, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 16) ordSrc1040 ordSrc1040_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 17, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 17) ordSrc1041 ordSrc1041_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 18, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 18) ordSrc1042 ordSrc1042_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 19, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 19) ordSrc1043 ordSrc1043_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 20, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 20) ordSrc1044 ordSrc1044_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 21, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 21) ordSrc1045 ordSrc1045_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 22, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 22) ordSrc1046 ordSrc1046_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 23, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 23) ordSrc1047 ordSrc1047_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 24, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 24) ordSrc1048 ordSrc1048_ok hall.1.1.1.1.1.1.1.2 c h
  | 25, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 25) ordSrc1049 ordSrc1049_ok hall.1.1.1.1.1.1.2 c h
  | 26, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 26) ordSrc1050 ordSrc1050_ok hall.1.1.1.1.1.2 c h
  | 27, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 27) ordSrc1051 ordSrc1051_ok hall.1.1.1.1.2 c h
  | 28, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 28) ordSrc1052 ordSrc1052_ok hall.1.1.1.2 c h
  | 29, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 29) ordSrc1053 ordSrc1053_ok hall.1.1.2 c h
  | 30, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 30) ordSrc1054 ordSrc1054_ok hall.1.2 c h
  | 31, h => exact ordEntry_sound τ ha lic w F (ordRowGet_32 31) ordSrc1055 ordSrc1055_ok hall.2 c h
  | _ + 32, h => cases h

private theorem ordChunk_33_ok : (checkOrdOpt (ordRowGet_33 0) ordSrc1056 && checkOrdOpt (ordRowGet_33 1) ordSrc1057 && checkOrdOpt (ordRowGet_33 2) ordSrc1058 && checkOrdOpt (ordRowGet_33 3) ordSrc1059 && checkOrdOpt (ordRowGet_33 4) ordSrc1060 && checkOrdOpt (ordRowGet_33 5) ordSrc1061 && checkOrdOpt (ordRowGet_33 6) ordSrc1062 && checkOrdOpt (ordRowGet_33 7) ordSrc1063 && checkOrdOpt (ordRowGet_33 8) ordSrc1064 && checkOrdOpt (ordRowGet_33 9) ordSrc1065 && checkOrdOpt (ordRowGet_33 10) ordSrc1066 && checkOrdOpt (ordRowGet_33 11) ordSrc1067 && checkOrdOpt (ordRowGet_33 12) ordSrc1068 && checkOrdOpt (ordRowGet_33 13) ordSrc1069 && checkOrdOpt (ordRowGet_33 14) ordSrc1070) = true := by decide +kernel
public theorem ordRowGet_33_sound {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ klTrial.value 16 klCurve)
    (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (off : Nat) (c : CompiledPN) (h : ordRowGet_33 off = some c) :
    c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) (innerVal w F τ) := by
  have hall := ordChunk_33_ok
  simp only [Bool.and_eq_true] at hall
  match off, h with
  | 0, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 0) ordSrc1056 ordSrc1056_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1 c h
  | 1, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 1) ordSrc1057 ordSrc1057_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 2, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 2) ordSrc1058 ordSrc1058_ok hall.1.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 3, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 3) ordSrc1059 ordSrc1059_ok hall.1.1.1.1.1.1.1.1.1.1.1.2 c h
  | 4, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 4) ordSrc1060 ordSrc1060_ok hall.1.1.1.1.1.1.1.1.1.1.2 c h
  | 5, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 5) ordSrc1061 ordSrc1061_ok hall.1.1.1.1.1.1.1.1.1.2 c h
  | 6, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 6) ordSrc1062 ordSrc1062_ok hall.1.1.1.1.1.1.1.1.2 c h
  | 7, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 7) ordSrc1063 ordSrc1063_ok hall.1.1.1.1.1.1.1.2 c h
  | 8, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 8) ordSrc1064 ordSrc1064_ok hall.1.1.1.1.1.1.2 c h
  | 9, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 9) ordSrc1065 ordSrc1065_ok hall.1.1.1.1.1.2 c h
  | 10, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 10) ordSrc1066 ordSrc1066_ok hall.1.1.1.1.2 c h
  | 11, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 11) ordSrc1067 ordSrc1067_ok hall.1.1.1.2 c h
  | 12, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 12) ordSrc1068 ordSrc1068_ok hall.1.1.2 c h
  | 13, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 13) ordSrc1069 ordSrc1069_ok hall.1.2 c h
  | 14, h => exact ordEntry_sound τ ha lic w F (ordRowGet_33 14) ordSrc1070 ordSrc1070_ok hall.2 c h
  | _ + 15, h => cases h

end MartonPFR.CertInner
