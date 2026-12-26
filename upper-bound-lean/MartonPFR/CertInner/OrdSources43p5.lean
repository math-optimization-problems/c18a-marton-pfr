module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p6

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc435 : OrdinarySource := .rule 218 0 (.sub ⟨_ordsources43_h84,_ordsources43_h85,_ordsources43_h86,_ordsources43_h87,_ordsources43_h88,_ordsources43_h89,_ordsources43_h90,_ordsources43_h91⟩ (.column 535 0 false ⟨218,_ordsources43_h84,_ordsources43_h92,_ordsources43_h85,_ordsources43_h85,_ordsources43_h93,_ordsources43_h93⟩) (.column 535 0 false ⟨218,_ordsources43_h85,_ordsources43_h94,_ordsources43_h85,_ordsources43_h85,_ordsources43_h93,_ordsources43_h93⟩) (.column 531 0 false ⟨218,_ordsources43_h86,_ordsources43_h95,_ordsources43_h96,_ordsources43_h96,_ordsources43_h97,_ordsources43_h97⟩) (.column 539 0 false ⟨218,_ordsources43_h87,_ordsources43_h98,_ordsources43_h87,_ordsources43_h87,_ordsources43_h99,_ordsources43_h99⟩))
theorem ordSrc435_ok : ordSrc435.check ordTable = true := ordCheck_of_fast ordSrc435 (by decide +kernel)

end MartonPFR.CertInner
