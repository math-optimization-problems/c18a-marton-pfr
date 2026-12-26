module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p0

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc384 : OrdinarySource := .rule 150 0 (.sub ⟨_ordsources38_h42,_ordsources38_h33,_ordsources38_h43,_ordsources38_h44,_ordsources38_h45,_ordsources38_h46,_ordsources38_h47,_ordsources38_h48⟩ (.column 466 0 false ⟨150,_ordsources38_h42,_ordsources38_h49,_ordsources38_h33,_ordsources38_h33,_ordsources38_h41,_ordsources38_h41⟩) (.column 466 0 false ⟨150,_ordsources38_h33,_ordsources38_h40,_ordsources38_h33,_ordsources38_h33,_ordsources38_h41,_ordsources38_h41⟩) (.column 469 0 false ⟨150,_ordsources38_h43,_ordsources38_h50,_ordsources38_h51,_ordsources38_h51,_ordsources38_h52,_ordsources38_h52⟩) (.column 470 0 false ⟨150,_ordsources38_h44,_ordsources38_h53,_ordsources38_h44,_ordsources38_h44,_ordsources38_h54,_ordsources38_h54⟩))
theorem ordSrc384_ok : ordSrc384.check ordTable = true := ordCheck_of_fast ordSrc384 (by decide +kernel)

end MartonPFR.CertInner
