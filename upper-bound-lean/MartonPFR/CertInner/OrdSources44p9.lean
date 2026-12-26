module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p2

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc449 : OrdinarySource := .rule 246 0 (.sub ⟨_ordsources44_h109,_ordsources44_h110,_ordsources44_h111,_ordsources44_h34,_ordsources44_h112,_ordsources44_h113,_ordsources44_h114,_ordsources44_h115⟩ (.column 556 0 false ⟨246,_ordsources44_h109,_ordsources44_h116,_ordsources44_h110,_ordsources44_h110,_ordsources44_h117,_ordsources44_h117⟩) (.column 556 0 false ⟨246,_ordsources44_h110,_ordsources44_h118,_ordsources44_h110,_ordsources44_h110,_ordsources44_h117,_ordsources44_h117⟩) (.column 547 0 false ⟨246,_ordsources44_h111,_ordsources44_h119,_ordsources44_h45,_ordsources44_h45,_ordsources44_h46,_ordsources44_h46⟩) (.column 546 0 false ⟨246,_ordsources44_h34,_ordsources44_h43,_ordsources44_h34,_ordsources44_h34,_ordsources44_h42,_ordsources44_h42⟩))
theorem ordSrc449_ok : ordSrc449.check ordTable = true := ordCheck_of_fast ordSrc449 (by decide +kernel)

end MartonPFR.CertInner
