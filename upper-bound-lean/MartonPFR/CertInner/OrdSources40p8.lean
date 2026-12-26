module

public import MartonPFR.CertInner.OrdSources40Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources41p6

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc408 : OrdinarySource := .rule 186 0 (.sub ⟨_ordsources40_h41,_ordsources40_h42,_ordsources40_h43,_ordsources40_h44,_ordsources40_h45,_ordsources40_h46,_ordsources40_h47,_ordsources40_h48⟩ (.column 494 0 false ⟨186,_ordsources40_h41,_ordsources40_h49,_ordsources40_h42,_ordsources40_h42,_ordsources40_h50,_ordsources40_h50⟩) (.column 494 0 false ⟨186,_ordsources40_h42,_ordsources40_h51,_ordsources40_h42,_ordsources40_h42,_ordsources40_h50,_ordsources40_h50⟩) (.column 493 0 false ⟨186,_ordsources40_h43,_ordsources40_h52,_ordsources40_h53,_ordsources40_h53,_ordsources40_h54,_ordsources40_h54⟩) (.column 507 0 false ⟨186,_ordsources40_h44,_ordsources40_h55,_ordsources40_h44,_ordsources40_h44,_ordsources40_h56,_ordsources40_h56⟩))
theorem ordSrc408_ok : ordSrc408.check ordTable = true := ordCheck_of_fast ordSrc408 (by decide +kernel)

end MartonPFR.CertInner
