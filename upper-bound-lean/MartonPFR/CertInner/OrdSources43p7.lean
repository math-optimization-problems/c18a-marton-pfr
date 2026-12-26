module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources42p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc437 : OrdinarySource := .rule 204 0 (.sub ⟨_ordsources43_h111,_ordsources43_h112,_ordsources43_h113,_ordsources43_h2,_ordsources43_h114,_ordsources43_h115,_ordsources43_h116,_ordsources43_h117⟩ (.column 528 0 false ⟨204,_ordsources43_h111,_ordsources43_h118,_ordsources43_h112,_ordsources43_h112,_ordsources43_h119,_ordsources43_h119⟩) (.column 528 0 false ⟨204,_ordsources43_h112,_ordsources43_h120,_ordsources43_h112,_ordsources43_h112,_ordsources43_h119,_ordsources43_h119⟩) (.column 541 0 false ⟨204,_ordsources43_h113,_ordsources43_h121,_ordsources43_h122,_ordsources43_h122,_ordsources43_h123,_ordsources43_h123⟩) (.column 536 0 false ⟨204,_ordsources43_h2,_ordsources43_h11,_ordsources43_h2,_ordsources43_h2,_ordsources43_h10,_ordsources43_h10⟩))
theorem ordSrc437_ok : ordSrc437.check ordTable = true := ordCheck_of_fast ordSrc437 (by decide +kernel)

end MartonPFR.CertInner
