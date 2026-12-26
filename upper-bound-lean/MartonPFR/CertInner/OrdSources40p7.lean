module

public import MartonPFR.CertInner.OrdSources40Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources40p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc407 : OrdinarySource := .rule 172 0 (.sub ⟨_ordsources40_h28,_ordsources40_h29,_ordsources40_h30,_ordsources40_h2,_ordsources40_h31,_ordsources40_h32,_ordsources40_h33,_ordsources40_h34⟩ (.column 491 0 false ⟨172,_ordsources40_h28,_ordsources40_h35,_ordsources40_h29,_ordsources40_h29,_ordsources40_h36,_ordsources40_h36⟩) (.column 491 0 false ⟨172,_ordsources40_h29,_ordsources40_h37,_ordsources40_h29,_ordsources40_h29,_ordsources40_h36,_ordsources40_h36⟩) (.column 504 0 false ⟨172,_ordsources40_h30,_ordsources40_h38,_ordsources40_h39,_ordsources40_h39,_ordsources40_h40,_ordsources40_h40⟩) (.column 495 0 false ⟨172,_ordsources40_h2,_ordsources40_h11,_ordsources40_h2,_ordsources40_h2,_ordsources40_h10,_ordsources40_h10⟩))
theorem ordSrc407_ok : ordSrc407.check ordTable = true := ordCheck_of_fast ordSrc407 (by decide +kernel)

end MartonPFR.CertInner
