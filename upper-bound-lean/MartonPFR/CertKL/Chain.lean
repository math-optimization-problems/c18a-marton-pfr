module

public import MartonPFR.CertKL.StepHelper
import MartonPFR.CertKL.Step0
import MartonPFR.CertKL.Step1
import MartonPFR.CertKL.Step2
import MartonPFR.CertKL.Step3
import MartonPFR.CertKL.Step4
import MartonPFR.CertKL.Step5
import MartonPFR.CertKL.Step6
import MartonPFR.CertKL.Step7
import MartonPFR.CertKL.Step8
import MartonPFR.CertKL.Step9
import MartonPFR.CertKL.Step10
import MartonPFR.CertKL.Step11
import MartonPFR.CertKL.Step12
import MartonPFR.CertKL.Step13
import MartonPFR.CertKL.Step14
import MartonPFR.CertKL.Step15
import MartonPFR.CertKL.Step16
import MartonPFR.CertKL.Step17
import MartonPFR.CertKL.Step18
import MartonPFR.CertKL.Step19
import MartonPFR.CertKL.Step20
import MartonPFR.CertKL.Step21
import MartonPFR.CertKL.Step22
import MartonPFR.CertKL.Step23
import MartonPFR.CertKL.Step24
import MartonPFR.CertKL.Step25
import MartonPFR.CertKL.Step26
import MartonPFR.CertKL.Step27
import MartonPFR.CertKL.Step28
import MartonPFR.CertKL.Step29
import MartonPFR.CertKL.Step30
import MartonPFR.CertKL.Step31
import MartonPFR.CertKL.Step32
import MartonPFR.CertKL.Step33
import MartonPFR.CertKL.Step34
import MartonPFR.CertKL.Step35
import MartonPFR.CertKL.Step36
import MartonPFR.CertKL.Step37
import MartonPFR.CertKL.Step38
import MartonPFR.CertKL.Step39
import MartonPFR.CertKL.Step40
import MartonPFR.CertKL.Step41
import MartonPFR.CertKL.Step42
import MartonPFR.CertKL.Step43
import MartonPFR.CertKL.Step44
import MartonPFR.CertKL.Step45
import MartonPFR.CertKL.Step46
import MartonPFR.CertKL.Step47
import MartonPFR.CertKL.Step48
import MartonPFR.CertKL.Step49
import MartonPFR.CertKL.Step50
import MartonPFR.CertKL.Step51
import MartonPFR.CertKL.Step52
import MartonPFR.CertKL.Step53
import MartonPFR.CertKL.Step54
import MartonPFR.CertInner.OrdSources40

open Convexity
open scoped Classical

namespace MartonPFR.CertKL
open MartonPFR.Certificate

public theorem universal_kl_final
    (hcurve : ∀ {β : ℝ}, UniversalKL β → ∀ (G : Type) [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
      (P : StdSimplex ℝ G) (j : Fin klCurve.size),
      KLCyclicLicense P (max 1 (β / klTrial.value) * (klCurve[j].a / (klCurve[j].den : ℝ)))
        (max 1 (β / klTrial.value) * (klCurve[j].b / (klCurve[j].den : ℝ)))) :
    UniversalKL ((396771739 : ℝ) / 100000000) := by
  have h0 : UniversalKL Step0.cap.value := elementary_universal_kl.mono (nat_le_klCap_value (by decide +kernel) (by decide +kernel))
  have r0 : UniversalKL Step0.result.value := Step0.advance h0 hcurve
  have h1 : UniversalKL Step1.cap.value := r0.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r1 : UniversalKL Step1.result.value := Step1.advance h1 hcurve
  have h2 : UniversalKL Step2.cap.value := r1.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r2 : UniversalKL Step2.result.value := Step2.advance h2 hcurve
  have h3 : UniversalKL Step3.cap.value := r2.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r3 : UniversalKL Step3.result.value := Step3.advance h3 hcurve
  have h4 : UniversalKL Step4.cap.value := r3.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r4 : UniversalKL Step4.result.value := Step4.advance h4 hcurve
  have h5 : UniversalKL Step5.cap.value := r4.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r5 : UniversalKL Step5.result.value := Step5.advance h5 hcurve
  have h6 : UniversalKL Step6.cap.value := r5.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r6 : UniversalKL Step6.result.value := Step6.advance h6 hcurve
  have h7 : UniversalKL Step7.cap.value := r6.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r7 : UniversalKL Step7.result.value := Step7.advance h7 hcurve
  have h8 : UniversalKL Step8.cap.value := r7.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r8 : UniversalKL Step8.result.value := Step8.advance h8 hcurve
  have h9 : UniversalKL Step9.cap.value := r8.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r9 : UniversalKL Step9.result.value := Step9.advance h9 hcurve
  have h10 : UniversalKL Step10.cap.value := r9.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r10 : UniversalKL Step10.result.value := Step10.advance h10 hcurve
  have h11 : UniversalKL Step11.cap.value := r10.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r11 : UniversalKL Step11.result.value := Step11.advance h11 hcurve
  have h12 : UniversalKL Step12.cap.value := r11.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r12 : UniversalKL Step12.result.value := Step12.advance h12 hcurve
  have h13 : UniversalKL Step13.cap.value := r12.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r13 : UniversalKL Step13.result.value := Step13.advance h13 hcurve
  have h14 : UniversalKL Step14.cap.value := r13.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r14 : UniversalKL Step14.result.value := Step14.advance h14 hcurve
  have h15 : UniversalKL Step15.cap.value := r14.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r15 : UniversalKL Step15.result.value := Step15.advance h15 hcurve
  have h16 : UniversalKL Step16.cap.value := r15.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r16 : UniversalKL Step16.result.value := Step16.advance h16 hcurve
  have h17 : UniversalKL Step17.cap.value := r16.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r17 : UniversalKL Step17.result.value := Step17.advance h17 hcurve
  have h18 : UniversalKL Step18.cap.value := r17.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r18 : UniversalKL Step18.result.value := Step18.advance h18 hcurve
  have h19 : UniversalKL Step19.cap.value := r18.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r19 : UniversalKL Step19.result.value := Step19.advance h19 hcurve
  have h20 : UniversalKL Step20.cap.value := r19.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r20 : UniversalKL Step20.result.value := Step20.advance h20 hcurve
  have h21 : UniversalKL Step21.cap.value := r20.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r21 : UniversalKL Step21.result.value := Step21.advance h21 hcurve
  have h22 : UniversalKL Step22.cap.value := r21.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r22 : UniversalKL Step22.result.value := Step22.advance h22 hcurve
  have h23 : UniversalKL Step23.cap.value := r22.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r23 : UniversalKL Step23.result.value := Step23.advance h23 hcurve
  have h24 : UniversalKL Step24.cap.value := r23.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r24 : UniversalKL Step24.result.value := Step24.advance h24 hcurve
  have h25 : UniversalKL Step25.cap.value := r24.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r25 : UniversalKL Step25.result.value := Step25.advance h25 hcurve
  have h26 : UniversalKL Step26.cap.value := r25.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r26 : UniversalKL Step26.result.value := Step26.advance h26 hcurve
  have h27 : UniversalKL Step27.cap.value := r26.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r27 : UniversalKL Step27.result.value := Step27.advance h27 hcurve
  have h28 : UniversalKL Step28.cap.value := r27.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r28 : UniversalKL Step28.result.value := Step28.advance h28 hcurve
  have h29 : UniversalKL Step29.cap.value := r28.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r29 : UniversalKL Step29.result.value := Step29.advance h29 hcurve
  have h30 : UniversalKL Step30.cap.value := r29.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r30 : UniversalKL Step30.result.value := Step30.advance h30 hcurve
  have h31 : UniversalKL Step31.cap.value := r30.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r31 : UniversalKL Step31.result.value := Step31.advance h31 hcurve
  have h32 : UniversalKL Step32.cap.value := r31.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r32 : UniversalKL Step32.result.value := Step32.advance h32 hcurve
  have h33 : UniversalKL Step33.cap.value := r32.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r33 : UniversalKL Step33.result.value := Step33.advance h33 hcurve
  have h34 : UniversalKL Step34.cap.value := r33.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r34 : UniversalKL Step34.result.value := Step34.advance h34 hcurve
  have h35 : UniversalKL Step35.cap.value := r34.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r35 : UniversalKL Step35.result.value := Step35.advance h35 hcurve
  have h36 : UniversalKL Step36.cap.value := r35.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r36 : UniversalKL Step36.result.value := Step36.advance h36 hcurve
  have h37 : UniversalKL Step37.cap.value := r36.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r37 : UniversalKL Step37.result.value := Step37.advance h37 hcurve
  have h38 : UniversalKL Step38.cap.value := r37.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r38 : UniversalKL Step38.result.value := Step38.advance h38 hcurve
  have h39 : UniversalKL Step39.cap.value := r38.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r39 : UniversalKL Step39.result.value := Step39.advance h39 hcurve
  have h40 : UniversalKL Step40.cap.value := r39.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r40 : UniversalKL Step40.result.value := Step40.advance h40 hcurve
  have h41 : UniversalKL Step41.cap.value := r40.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r41 : UniversalKL Step41.result.value := Step41.advance h41 hcurve
  have h42 : UniversalKL Step42.cap.value := r41.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r42 : UniversalKL Step42.result.value := Step42.advance h42 hcurve
  have h43 : UniversalKL Step43.cap.value := r42.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r43 : UniversalKL Step43.result.value := Step43.advance h43 hcurve
  have h44 : UniversalKL Step44.cap.value := r43.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r44 : UniversalKL Step44.result.value := Step44.advance h44 hcurve
  have h45 : UniversalKL Step45.cap.value := r44.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r45 : UniversalKL Step45.result.value := Step45.advance h45 hcurve
  have h46 : UniversalKL Step46.cap.value := r45.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r46 : UniversalKL Step46.result.value := Step46.advance h46 hcurve
  have h47 : UniversalKL Step47.cap.value := r46.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r47 : UniversalKL Step47.result.value := Step47.advance h47 hcurve
  have h48 : UniversalKL Step48.cap.value := r47.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r48 : UniversalKL Step48.result.value := Step48.advance h48 hcurve
  have h49 : UniversalKL Step49.cap.value := r48.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r49 : UniversalKL Step49.result.value := Step49.advance h49 hcurve
  have h50 : UniversalKL Step50.cap.value := r49.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r50 : UniversalKL Step50.result.value := Step50.advance h50 hcurve
  have h51 : UniversalKL Step51.cap.value := r50.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r51 : UniversalKL Step51.result.value := Step51.advance h51 hcurve
  have h52 : UniversalKL Step52.cap.value := r51.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r52 : UniversalKL Step52.result.value := Step52.advance h52 hcurve
  have h53 : UniversalKL Step53.cap.value := r52.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r53 : UniversalKL Step53.result.value := Step53.advance h53 hcurve
  have h54 : UniversalKL Step54.cap.value := r53.mono (klCap_value_le (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r54 : UniversalKL Step54.result.value := Step54.advance h54 hcurve
  exact r54.mono (klCap_value_le_div (by decide +kernel) (by decide +kernel) (by decide +kernel))

end MartonPFR.CertKL
