module

public import MartonPFR.CertInner.OrdSources40Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources42p3

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc403 : OrdinarySource := .rule 180 0 (.sub ⟨_ordsources40_h17,_ordsources40_h18,_ordsources40_h19,_ordsources40_h4,_ordsources40_h20,_ordsources40_h21,_ordsources40_h22,_ordsources40_h23⟩ (.column 499 0 false ⟨180,_ordsources40_h17,_ordsources40_h24,_ordsources40_h18,_ordsources40_h18,_ordsources40_h25,_ordsources40_h25⟩) (.column 499 0 false ⟨180,_ordsources40_h18,_ordsources40_h26,_ordsources40_h18,_ordsources40_h18,_ordsources40_h25,_ordsources40_h25⟩) (.column 495 0 false ⟨180,_ordsources40_h19,_ordsources40_h27,_ordsources40_h2,_ordsources40_h2,_ordsources40_h10,_ordsources40_h10⟩) (.column 492 0 false ⟨180,_ordsources40_h4,_ordsources40_h15,_ordsources40_h4,_ordsources40_h4,_ordsources40_h16,_ordsources40_h16⟩))
theorem ordSrc403_ok : ordSrc403.check ordTable = true := ordCheck_of_fast ordSrc403 (by decide +kernel)

end MartonPFR.CertInner
