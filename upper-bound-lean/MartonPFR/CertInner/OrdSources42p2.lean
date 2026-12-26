module

public import MartonPFR.CertInner.OrdSources42Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45p6

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc422 : OrdinarySource := .rule 229 0 (.sub ⟨_ordsources42_h17,_ordsources42_h18,_ordsources42_h19,_ordsources42_h20,_ordsources42_h21,_ordsources42_h22,_ordsources42_h23,_ordsources42_h24⟩ (.column 523 0 false ⟨229,_ordsources42_h17,_ordsources42_h25,_ordsources42_h18,_ordsources42_h18,_ordsources42_h26,_ordsources42_h26⟩) (.column 523 0 false ⟨229,_ordsources42_h18,_ordsources42_h27,_ordsources42_h18,_ordsources42_h18,_ordsources42_h26,_ordsources42_h26⟩) (.column 524 0 false ⟨229,_ordsources42_h19,_ordsources42_h28,_ordsources42_h29,_ordsources42_h29,_ordsources42_h30,_ordsources42_h30⟩) (.column 525 0 false ⟨229,_ordsources42_h20,_ordsources42_h31,_ordsources42_h20,_ordsources42_h20,_ordsources42_h32,_ordsources42_h32⟩))
theorem ordSrc422_ok : ordSrc422.check ordTable = true := ordCheck_of_fast ordSrc422 (by decide +kernel)

end MartonPFR.CertInner
