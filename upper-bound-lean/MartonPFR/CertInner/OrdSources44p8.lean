module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p7

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc448 : OrdinarySource := .rule 243 0 (.sub ⟨_ordsources44_h95,_ordsources44_h45,_ordsources44_h96,_ordsources44_h97,_ordsources44_h98,_ordsources44_h99,_ordsources44_h100,_ordsources44_h101⟩ (.column 547 0 false ⟨243,_ordsources44_h95,_ordsources44_h102,_ordsources44_h45,_ordsources44_h45,_ordsources44_h46,_ordsources44_h46⟩) (.column 547 0 false ⟨243,_ordsources44_h45,_ordsources44_h103,_ordsources44_h45,_ordsources44_h45,_ordsources44_h46,_ordsources44_h46⟩) (.column 554 0 false ⟨243,_ordsources44_h96,_ordsources44_h104,_ordsources44_h105,_ordsources44_h105,_ordsources44_h106,_ordsources44_h106⟩) (.column 555 0 false ⟨243,_ordsources44_h97,_ordsources44_h107,_ordsources44_h97,_ordsources44_h97,_ordsources44_h108,_ordsources44_h108⟩))
theorem ordSrc448_ok : ordSrc448.check ordTable = true := ordCheck_of_fast ordSrc448 (by decide +kernel)

end MartonPFR.CertInner
