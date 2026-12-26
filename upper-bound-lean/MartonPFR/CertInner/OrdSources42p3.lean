module

public import MartonPFR.CertInner.OrdSources42Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources42p4

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc423 : OrdinarySource := .rule 188 0 (.sub ⟨_ordsources42_h33,_ordsources42_h34,_ordsources42_h35,_ordsources42_h36,_ordsources42_h37,_ordsources42_h38,_ordsources42_h39,_ordsources42_h40⟩ (.column 507 0 false ⟨188,_ordsources42_h33,_ordsources42_h41,_ordsources42_h34,_ordsources42_h34,_ordsources42_h42,_ordsources42_h42⟩) (.column 507 0 false ⟨188,_ordsources42_h34,_ordsources42_h43,_ordsources42_h34,_ordsources42_h34,_ordsources42_h42,_ordsources42_h42⟩) (.column 526 0 false ⟨188,_ordsources42_h35,_ordsources42_h44,_ordsources42_h45,_ordsources42_h45,_ordsources42_h46,_ordsources42_h46⟩) (.column 516 0 false ⟨188,_ordsources42_h36,_ordsources42_h47,_ordsources42_h36,_ordsources42_h36,_ordsources42_h48,_ordsources42_h48⟩))
theorem ordSrc423_ok : ordSrc423.check ordTable = true := ordCheck_of_fast ordSrc423 (by decide +kernel)

end MartonPFR.CertInner
