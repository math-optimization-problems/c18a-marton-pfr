module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources40p0

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc440 : OrdinarySource := .rule 213 0 (.sub ⟨_ordsources44_h1,_ordsources44_h2,_ordsources44_h3,_ordsources44_h4,_ordsources44_h5,_ordsources44_h6,_ordsources44_h7,_ordsources44_h8⟩ (.column 533 0 false ⟨213,_ordsources44_h1,_ordsources44_h9,_ordsources44_h2,_ordsources44_h2,_ordsources44_h10,_ordsources44_h10⟩) (.column 533 0 false ⟨213,_ordsources44_h2,_ordsources44_h11,_ordsources44_h2,_ordsources44_h2,_ordsources44_h10,_ordsources44_h10⟩) (.column 532 0 false ⟨213,_ordsources44_h3,_ordsources44_h12,_ordsources44_h13,_ordsources44_h13,_ordsources44_h14,_ordsources44_h14⟩) (.column 544 0 false ⟨213,_ordsources44_h4,_ordsources44_h15,_ordsources44_h4,_ordsources44_h4,_ordsources44_h16,_ordsources44_h16⟩))
theorem ordSrc440_ok : ordSrc440.check ordTable = true := ordCheck_of_fast ordSrc440 (by decide +kernel)

end MartonPFR.CertInner
