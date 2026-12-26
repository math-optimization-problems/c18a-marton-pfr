module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources46s

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc442 : OrdinarySource := .rule 250 0 (.sub ⟨_ordsources44_h33,_ordsources44_h34,_ordsources44_h35,_ordsources44_h36,_ordsources44_h37,_ordsources44_h38,_ordsources44_h39,_ordsources44_h40⟩ (.column 546 0 false ⟨250,_ordsources44_h33,_ordsources44_h41,_ordsources44_h34,_ordsources44_h34,_ordsources44_h42,_ordsources44_h42⟩) (.column 546 0 false ⟨250,_ordsources44_h34,_ordsources44_h43,_ordsources44_h34,_ordsources44_h34,_ordsources44_h42,_ordsources44_h42⟩) (.column 547 0 false ⟨250,_ordsources44_h35,_ordsources44_h44,_ordsources44_h45,_ordsources44_h45,_ordsources44_h46,_ordsources44_h46⟩) (.column 548 0 false ⟨250,_ordsources44_h36,_ordsources44_h47,_ordsources44_h36,_ordsources44_h36,_ordsources44_h48,_ordsources44_h48⟩))
theorem ordSrc442_ok : ordSrc442.check ordTable = true := ordCheck_of_fast ordSrc442 (by decide +kernel)

end MartonPFR.CertInner
