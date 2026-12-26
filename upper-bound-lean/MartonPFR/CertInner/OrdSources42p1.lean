module

public import MartonPFR.CertInner.OrdSources42Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources40p3

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc421 : OrdinarySource := .rule 172 0 (.sub ⟨_ordsources42_h1,_ordsources42_h2,_ordsources42_h3,_ordsources42_h4,_ordsources42_h5,_ordsources42_h6,_ordsources42_h7,_ordsources42_h8⟩ (.column 504 0 false ⟨172,_ordsources42_h1,_ordsources42_h9,_ordsources42_h2,_ordsources42_h2,_ordsources42_h10,_ordsources42_h10⟩) (.column 504 0 false ⟨172,_ordsources42_h2,_ordsources42_h11,_ordsources42_h2,_ordsources42_h2,_ordsources42_h10,_ordsources42_h10⟩) (.column 477 0 false ⟨172,_ordsources42_h3,_ordsources42_h12,_ordsources42_h13,_ordsources42_h13,_ordsources42_h14,_ordsources42_h14⟩) (.column 495 0 false ⟨172,_ordsources42_h4,_ordsources42_h15,_ordsources42_h4,_ordsources42_h4,_ordsources42_h16,_ordsources42_h16⟩))
theorem ordSrc421_ok : ordSrc421.check ordTable = true := ordCheck_of_fast ordSrc421 (by decide +kernel)

end MartonPFR.CertInner
