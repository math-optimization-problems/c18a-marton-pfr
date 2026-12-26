module

public import MartonPFR.CertInner.OrdSources42Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources42p2

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc428 : OrdinarySource := .rule 214 0 (.sub ⟨_ordsources42_h92,_ordsources42_h93,_ordsources42_h94,_ordsources42_h95,_ordsources42_h96,_ordsources42_h97,_ordsources42_h98,_ordsources42_h99⟩ (.column 534 0 false ⟨214,_ordsources42_h92,_ordsources42_h100,_ordsources42_h93,_ordsources42_h93,_ordsources42_h101,_ordsources42_h101⟩) (.column 534 0 false ⟨214,_ordsources42_h93,_ordsources42_h102,_ordsources42_h93,_ordsources42_h93,_ordsources42_h101,_ordsources42_h101⟩) (.column 531 0 false ⟨214,_ordsources42_h94,_ordsources42_h103,_ordsources42_h77,_ordsources42_h77,_ordsources42_h85,_ordsources42_h85⟩) (.column 535 0 false ⟨214,_ordsources42_h95,_ordsources42_h104,_ordsources42_h95,_ordsources42_h95,_ordsources42_h105,_ordsources42_h105⟩))
theorem ordSrc428_ok : ordSrc428.check ordTable = true := ordCheck_of_fast ordSrc428 (by decide +kernel)

end MartonPFR.CertInner
