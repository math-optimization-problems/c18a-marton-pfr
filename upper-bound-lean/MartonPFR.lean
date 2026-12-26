module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
Portions adapted from MIT-licensed work by Anders Houlberg (2026), Ali Uyar (2026),
and Rahim Iqbal (2026).
-/

public import MartonPFR.PureKLBootstrap
public import MartonPFR.CertKL.Chain
public import MartonPFR.CertInner.Curve

@[expose] public section

namespace MartonPFR

theorem universal_kl_bound : UniversalKL ((396771739 : ℝ) / 100000000) :=
  MartonPFR.CertKL.universal_kl_final MartonPFR.CertInner.pure_kl_curve_licensed

end MartonPFR
