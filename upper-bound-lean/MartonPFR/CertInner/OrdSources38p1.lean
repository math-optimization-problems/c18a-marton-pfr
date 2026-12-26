module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources38p4

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc381 : OrdinarySource := .rule 138 0 (.sub ⟨_ordsources38_h1,_ordsources38_h2,_ordsources38_h3,_ordsources38_h4,_ordsources38_h5,_ordsources38_h6,_ordsources38_h7,_ordsources38_h8⟩ (.column 463 0 false ⟨138,_ordsources38_h1,_ordsources38_h9,_ordsources38_h2,_ordsources38_h2,_ordsources38_h10,_ordsources38_h10⟩) (.column 463 0 false ⟨138,_ordsources38_h2,_ordsources38_h11,_ordsources38_h2,_ordsources38_h2,_ordsources38_h10,_ordsources38_h10⟩) (.column 433 0 false ⟨138,_ordsources38_h3,_ordsources38_h12,_ordsources38_h13,_ordsources38_h13,_ordsources38_h14,_ordsources38_h14⟩) (.column 464 0 false ⟨138,_ordsources38_h4,_ordsources38_h15,_ordsources38_h4,_ordsources38_h4,_ordsources38_h16,_ordsources38_h16⟩))
theorem ordSrc381_ok : ordSrc381.check ordTable = true := ordCheck_of_fast ordSrc381 (by decide +kernel)

end MartonPFR.CertInner
