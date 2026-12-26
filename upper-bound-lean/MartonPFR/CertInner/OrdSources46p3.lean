module

public import MartonPFR.CertInner.OrdSources46Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p6

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc463 : OrdinarySource := .rule 246 0 (.sub ⟨_ordsources46_h57,_ordsources46_h4,_ordsources46_h58,_ordsources46_h59,_ordsources46_h60,_ordsources46_h61,_ordsources46_h62,_ordsources46_h63⟩ (.column 563 0 false ⟨246,_ordsources46_h57,_ordsources46_h64,_ordsources46_h4,_ordsources46_h4,_ordsources46_h16,_ordsources46_h16⟩) (.column 563 0 false ⟨246,_ordsources46_h4,_ordsources46_h15,_ordsources46_h4,_ordsources46_h4,_ordsources46_h16,_ordsources46_h16⟩) (.column 556 0 false ⟨246,_ordsources46_h58,_ordsources46_h65,_ordsources46_h66,_ordsources46_h66,_ordsources46_h67,_ordsources46_h67⟩) (.column 546 0 false ⟨246,_ordsources46_h59,_ordsources46_h68,_ordsources46_h59,_ordsources46_h59,_ordsources46_h69,_ordsources46_h69⟩))
theorem ordSrc463_ok : ordSrc463.check ordTable = true := ordCheck_of_fast ordSrc463 (by decide +kernel)

end MartonPFR.CertInner
