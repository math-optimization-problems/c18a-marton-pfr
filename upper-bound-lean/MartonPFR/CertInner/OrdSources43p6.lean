module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p1

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc436 : OrdinarySource := .rule 220 0 (.sub ⟨_ordsources43_h100,_ordsources43_h4,_ordsources43_h101,_ordsources43_h102,_ordsources43_h103,_ordsources43_h104,_ordsources43_h105,_ordsources43_h106⟩ (.column 539 0 false ⟨220,_ordsources43_h100,_ordsources43_h107,_ordsources43_h87,_ordsources43_h87,_ordsources43_h99,_ordsources43_h99⟩) (.column 534 0 false ⟨220,_ordsources43_h4,_ordsources43_h15,_ordsources43_h4,_ordsources43_h4,_ordsources43_h16,_ordsources43_h16⟩) (.column 531 0 false ⟨220,_ordsources43_h101,_ordsources43_h108,_ordsources43_h96,_ordsources43_h96,_ordsources43_h97,_ordsources43_h97⟩) (.column 540 0 false ⟨220,_ordsources43_h102,_ordsources43_h109,_ordsources43_h102,_ordsources43_h102,_ordsources43_h110,_ordsources43_h110⟩))
theorem ordSrc436_ok : ordSrc436.check ordTable = true := ordCheck_of_fast ordSrc436 (by decide +kernel)

end MartonPFR.CertInner
