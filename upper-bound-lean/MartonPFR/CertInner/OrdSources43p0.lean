module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p0

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc430 : OrdinarySource := .rule 212 0 (.sub ⟨_ordsources43_h1,_ordsources43_h2,_ordsources43_h3,_ordsources43_h4,_ordsources43_h5,_ordsources43_h6,_ordsources43_h7,_ordsources43_h8⟩ (.column 536 0 false ⟨212,_ordsources43_h1,_ordsources43_h9,_ordsources43_h2,_ordsources43_h2,_ordsources43_h10,_ordsources43_h10⟩) (.column 536 0 false ⟨212,_ordsources43_h2,_ordsources43_h11,_ordsources43_h2,_ordsources43_h2,_ordsources43_h10,_ordsources43_h10⟩) (.column 510 0 false ⟨212,_ordsources43_h3,_ordsources43_h12,_ordsources43_h13,_ordsources43_h13,_ordsources43_h14,_ordsources43_h14⟩) (.column 534 0 false ⟨212,_ordsources43_h4,_ordsources43_h15,_ordsources43_h4,_ordsources43_h4,_ordsources43_h16,_ordsources43_h16⟩))
theorem ordSrc430_ok : ordSrc430.check ordTable = true := ordCheck_of_fast ordSrc430 (by decide +kernel)

end MartonPFR.CertInner
