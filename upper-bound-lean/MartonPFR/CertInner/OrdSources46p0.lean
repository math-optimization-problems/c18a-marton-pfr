module

public import MartonPFR.CertInner.OrdSources46Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p4

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc460 : OrdinarySource := .rule 245 0 (.sub ⟨_ordsources46_h1,_ordsources46_h2,_ordsources46_h3,_ordsources46_h4,_ordsources46_h5,_ordsources46_h6,_ordsources46_h7,_ordsources46_h8⟩ (.column 555 0 false ⟨245,_ordsources46_h1,_ordsources46_h9,_ordsources46_h2,_ordsources46_h2,_ordsources46_h10,_ordsources46_h10⟩) (.column 555 0 false ⟨245,_ordsources46_h2,_ordsources46_h11,_ordsources46_h2,_ordsources46_h2,_ordsources46_h10,_ordsources46_h10⟩) (.column 554 0 false ⟨245,_ordsources46_h3,_ordsources46_h12,_ordsources46_h13,_ordsources46_h13,_ordsources46_h14,_ordsources46_h14⟩) (.column 563 0 false ⟨245,_ordsources46_h4,_ordsources46_h15,_ordsources46_h4,_ordsources46_h4,_ordsources46_h16,_ordsources46_h16⟩))
theorem ordSrc460_ok : ordSrc460.check ordTable = true := ordCheck_of_fast ordSrc460 (by decide +kernel)

end MartonPFR.CertInner
