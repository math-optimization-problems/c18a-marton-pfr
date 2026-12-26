module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources42p1

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc388 : OrdinarySource := .rule 166 0 (.sub ⟨_ordsources38_h90,_ordsources38_h91,_ordsources38_h92,_ordsources38_h93,_ordsources38_h94,_ordsources38_h95,_ordsources38_h96,_ordsources38_h97⟩ (.column 477 0 false ⟨166,_ordsources38_h90,_ordsources38_h98,_ordsources38_h91,_ordsources38_h91,_ordsources38_h99,_ordsources38_h99⟩) (.column 477 0 false ⟨166,_ordsources38_h91,_ordsources38_h100,_ordsources38_h91,_ordsources38_h91,_ordsources38_h99,_ordsources38_h99⟩) (.column 478 0 false ⟨166,_ordsources38_h92,_ordsources38_h101,_ordsources38_h102,_ordsources38_h102,_ordsources38_h103,_ordsources38_h103⟩) (.column 479 0 false ⟨166,_ordsources38_h93,_ordsources38_h104,_ordsources38_h93,_ordsources38_h93,_ordsources38_h105,_ordsources38_h105⟩))
theorem ordSrc388_ok : ordSrc388.check ordTable = true := ordCheck_of_fast ordSrc388 (by decide +kernel)

end MartonPFR.CertInner
