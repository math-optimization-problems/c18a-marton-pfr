module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p0

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc385 : OrdinarySource := .rule 148 0 (.sub ⟨_ordsources38_h55,_ordsources38_h56,_ordsources38_h57,_ordsources38_h33,_ordsources38_h58,_ordsources38_h59,_ordsources38_h60,_ordsources38_h61⟩ (.column 471 0 false ⟨148,_ordsources38_h55,_ordsources38_h62,_ordsources38_h56,_ordsources38_h56,_ordsources38_h63,_ordsources38_h63⟩) (.column 471 0 false ⟨148,_ordsources38_h56,_ordsources38_h64,_ordsources38_h56,_ordsources38_h56,_ordsources38_h63,_ordsources38_h63⟩) (.column 465 0 false ⟨148,_ordsources38_h57,_ordsources38_h65,_ordsources38_h20,_ordsources38_h20,_ordsources38_h30,_ordsources38_h30⟩) (.column 466 0 false ⟨148,_ordsources38_h33,_ordsources38_h40,_ordsources38_h33,_ordsources38_h33,_ordsources38_h41,_ordsources38_h41⟩))
theorem ordSrc385_ok : ordSrc385.check ordTable = true := ordCheck_of_fast ordSrc385 (by decide +kernel)

end MartonPFR.CertInner
