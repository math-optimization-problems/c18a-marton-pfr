module

public import MartonPFR.CertKL.Table
public import MartonPFR.PureKLBootstrap

open Convexity
open scoped Classical

namespace MartonPFR.CertKL
open MartonPFR.Certificate

public theorem klCap_value_le {a b : KLCap}
    (ha : 0 < a.den) (hb : 0 < b.den) (h : a.num * b.den ≤ b.num * a.den) :
    a.value ≤ b.value := by
  unfold KLCap.value
  have ha' : (0 : ℝ) < a.den := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.den := by exact_mod_cast hb
  rw [div_le_div_iff₀ ha' hb']
  exact_mod_cast h

public theorem klCap_value_le_div {a : KLCap} {p q : Nat}
    (ha : 0 < a.den) (hq : 0 < q) (h : a.num * q ≤ p * a.den) :
    a.value ≤ (p : ℝ) / (q : ℝ) := by
  exact klCap_value_le (b := ⟨p, q⟩) ha hq h

public theorem nat_le_klCap_value {n : Nat} {b : KLCap}
    (hb : 0 < b.den) (h : n * b.den ≤ b.num) :
    (n : ℝ) ≤ b.value := by
  have h1 := klCap_value_le (a := ⟨n, 1⟩) (b := b) Nat.zero_lt_one hb (by simpa using h)
  simpa [KLCap.value] using h1

public theorem license_scaled_pt {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    {P : StdSimplex ℝ G} {cap base : KLCap} {idx : Nat} {orig pt : KLCurvePoint}
    (hlt : idx < klCurve.size)
    (hopt : klCurve[idx]? = some orig)
    (hcurve : ∀ j : Fin klCurve.size,
      KLCyclicLicense P (max 1 (cap.value / base.value) * ((klCurve[j].a : ℝ) / (klCurve[j].den : ℝ)))
        (max 1 (cap.value / base.value) * ((klCurve[j].b : ℝ) / (klCurve[j].den : ℝ))))
    (hge : base.num * cap.den ≤ cap.num * base.den)
    (hc : 0 < cap.den) (hbn : 0 < base.num) (hbd : 0 < base.den)
    (ho : 0 < orig.den) (hp : 0 < pt.den)
    (ha : cap.num * base.den * orig.a * pt.den = cap.den * base.num * orig.den * pt.a)
    (hb : cap.num * base.den * orig.b * pt.den = cap.den * base.num * orig.den * pt.b) :
    KLCyclicLicense P ((pt.a : ℝ) / (pt.den : ℝ)) ((pt.b : ℝ) / (pt.den : ℝ)) := by
  have hh := hcurve ⟨idx, hlt⟩
  rw [arr_fin_eq hopt hlt] at hh
  have hc' : (0 : ℝ) < cap.den := by exact_mod_cast hc
  have hbn' : (0 : ℝ) < base.num := by exact_mod_cast hbn
  have hbd' : (0 : ℝ) < base.den := by exact_mod_cast hbd
  have ho' : (0 : ℝ) < orig.den := by exact_mod_cast ho
  have hp' : (0 : ℝ) < pt.den := by exact_mod_cast hp
  have hbv : (0 : ℝ) < base.value := div_pos hbn' hbd'
  have h1le : (1 : ℝ) ≤ cap.value / base.value := by
    rw [le_div_iff₀ hbv, one_mul]
    exact klCap_value_le hbd hc hge
  have hmax : max (1 : ℝ) (cap.value / base.value) = cap.value / base.value := max_eq_right h1le
  have hfac : ∀ (x y : Nat),
      cap.num * base.den * x * pt.den = cap.den * base.num * orig.den * y →
      max (1 : ℝ) (cap.value / base.value) * ((x : ℝ) / (orig.den : ℝ)) = (y : ℝ) / (pt.den : ℝ) := by
    intro x y heq
    rw [hmax, KLCap.value, KLCap.value]
    have heqR : (cap.num : ℝ) * base.den * x * pt.den = cap.den * base.num * orig.den * y := by
      exact_mod_cast heq
    field_simp [hc'.ne', hbn'.ne', hbd'.ne', ho'.ne', hp'.ne']
    linarith
  rw [hfac orig.a pt.a ha, hfac orig.b pt.b hb] at hh
  exact hh

public theorem license_unscaled_pt {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    {P : StdSimplex ℝ G} {cap base : KLCap} {idx : Nat} {orig pt : KLCurvePoint}
    (hlt : idx < klCurve.size)
    (hopt : klCurve[idx]? = some orig)
    (hcurve : ∀ j : Fin klCurve.size,
      KLCyclicLicense P (max 1 (cap.value / base.value) * ((klCurve[j].a : ℝ) / (klCurve[j].den : ℝ)))
        (max 1 (cap.value / base.value) * ((klCurve[j].b : ℝ) / (klCurve[j].den : ℝ))))
    (hle : cap.num * base.den ≤ base.num * cap.den)
    (hc : 0 < cap.den) (hbn : 0 < base.num) (hbd : 0 < base.den)
    (ho : 0 < orig.den) (hp : 0 < pt.den)
    (ha : orig.a * pt.den = orig.den * pt.a)
    (hb : orig.b * pt.den = orig.den * pt.b) :
    KLCyclicLicense P ((pt.a : ℝ) / (pt.den : ℝ)) ((pt.b : ℝ) / (pt.den : ℝ)) := by
  have hh := hcurve ⟨idx, hlt⟩
  rw [arr_fin_eq hopt hlt] at hh
  have hc' : (0 : ℝ) < cap.den := by exact_mod_cast hc
  have hbn' : (0 : ℝ) < base.num := by exact_mod_cast hbn
  have hbd' : (0 : ℝ) < base.den := by exact_mod_cast hbd
  have ho' : (0 : ℝ) < orig.den := by exact_mod_cast ho
  have hp' : (0 : ℝ) < pt.den := by exact_mod_cast hp
  have hbv : (0 : ℝ) < base.value := div_pos hbn' hbd'
  have hle1 : cap.value / base.value ≤ 1 := by
    rw [div_le_iff₀ hbv, one_mul]
    exact klCap_value_le hc hbd hle
  have hmax : max (1 : ℝ) (cap.value / base.value) = 1 := max_eq_left hle1
  have hfac : ∀ (x y : Nat),
      x * pt.den = orig.den * y →
      max (1 : ℝ) (cap.value / base.value) * ((x : ℝ) / (orig.den : ℝ)) = (y : ℝ) / (pt.den : ℝ) := by
    intro x y heq
    rw [hmax, one_mul, div_eq_div_iff ho'.ne' hp'.ne']
    have hR : (x : ℝ) * pt.den = orig.den * y := by exact_mod_cast heq
    linarith
  rw [hfac orig.a pt.a ha, hfac orig.b pt.b hb] at hh
  exact hh

end MartonPFR.CertKL
