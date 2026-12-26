module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources42p6

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc432 : OrdinarySource := .rule 212 0 (.sub ⟨_ordsources43_h33,_ordsources43_h34,_ordsources43_h35,_ordsources43_h4,_ordsources43_h36,_ordsources43_h37,_ordsources43_h38,_ordsources43_h39⟩ (.column 538 0 false ⟨212,_ordsources43_h33,_ordsources43_h40,_ordsources43_h34,_ordsources43_h34,_ordsources43_h41,_ordsources43_h41⟩) (.column 538 0 false ⟨212,_ordsources43_h34,_ordsources43_h42,_ordsources43_h34,_ordsources43_h34,_ordsources43_h41,_ordsources43_h41⟩) (.column 536 0 false ⟨212,_ordsources43_h35,_ordsources43_h43,_ordsources43_h2,_ordsources43_h2,_ordsources43_h10,_ordsources43_h10⟩) (.column 534 0 false ⟨212,_ordsources43_h4,_ordsources43_h15,_ordsources43_h4,_ordsources43_h4,_ordsources43_h16,_ordsources43_h16⟩))
theorem ordSrc432_ok : ordSrc432.check ordTable = true := ordCheck_of_fast ordSrc432 (by decide +kernel)

end MartonPFR.CertInner
