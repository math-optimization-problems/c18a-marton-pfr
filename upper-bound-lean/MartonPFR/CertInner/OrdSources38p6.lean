module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources38p2

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc386 : OrdinarySource := .rule 134 0 (.sub ⟨_ordsources38_h66,_ordsources38_h18,_ordsources38_h67,_ordsources38_h2,_ordsources38_h68,_ordsources38_h69,_ordsources38_h70,_ordsources38_h71⟩ (.column 462 0 false ⟨134,_ordsources38_h66,_ordsources38_h72,_ordsources38_h18,_ordsources38_h18,_ordsources38_h27,_ordsources38_h27⟩) (.column 462 0 false ⟨134,_ordsources38_h18,_ordsources38_h26,_ordsources38_h18,_ordsources38_h18,_ordsources38_h27,_ordsources38_h27⟩) (.column 433 0 false ⟨134,_ordsources38_h67,_ordsources38_h73,_ordsources38_h13,_ordsources38_h13,_ordsources38_h14,_ordsources38_h14⟩) (.column 463 0 false ⟨134,_ordsources38_h2,_ordsources38_h11,_ordsources38_h2,_ordsources38_h2,_ordsources38_h10,_ordsources38_h10⟩))
theorem ordSrc386_ok : ordSrc386.check ordTable = true := ordCheck_of_fast ordSrc386 (by decide +kernel)

end MartonPFR.CertInner
