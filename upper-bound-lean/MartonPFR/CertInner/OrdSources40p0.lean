module

public import MartonPFR.CertInner.OrdSources40Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources38p7

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc400 : OrdinarySource := .rule 180 0 (.sub ⟨_ordsources40_h1,_ordsources40_h2,_ordsources40_h3,_ordsources40_h4,_ordsources40_h5,_ordsources40_h6,_ordsources40_h7,_ordsources40_h8⟩ (.column 495 0 false ⟨180,_ordsources40_h1,_ordsources40_h9,_ordsources40_h2,_ordsources40_h2,_ordsources40_h10,_ordsources40_h10⟩) (.column 495 0 false ⟨180,_ordsources40_h2,_ordsources40_h11,_ordsources40_h2,_ordsources40_h2,_ordsources40_h10,_ordsources40_h10⟩) (.column 477 0 false ⟨180,_ordsources40_h3,_ordsources40_h12,_ordsources40_h13,_ordsources40_h13,_ordsources40_h14,_ordsources40_h14⟩) (.column 492 0 false ⟨180,_ordsources40_h4,_ordsources40_h15,_ordsources40_h4,_ordsources40_h4,_ordsources40_h16,_ordsources40_h16⟩))
theorem ordSrc400_ok : ordSrc400.check ordTable = true := ordCheck_of_fast ordSrc400 (by decide +kernel)

end MartonPFR.CertInner
