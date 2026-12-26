module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45s

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc382 : OrdinarySource := .rule 140 0 (.sub ⟨_ordsources38_h17,_ordsources38_h18,_ordsources38_h19,_ordsources38_h20,_ordsources38_h21,_ordsources38_h22,_ordsources38_h23,_ordsources38_h24⟩ (.column 464 0 false ⟨140,_ordsources38_h17,_ordsources38_h25,_ordsources38_h4,_ordsources38_h4,_ordsources38_h16,_ordsources38_h16⟩) (.column 462 0 false ⟨140,_ordsources38_h18,_ordsources38_h26,_ordsources38_h18,_ordsources38_h18,_ordsources38_h27,_ordsources38_h27⟩) (.column 433 0 false ⟨140,_ordsources38_h19,_ordsources38_h28,_ordsources38_h13,_ordsources38_h13,_ordsources38_h14,_ordsources38_h14⟩) (.column 465 0 false ⟨140,_ordsources38_h20,_ordsources38_h29,_ordsources38_h20,_ordsources38_h20,_ordsources38_h30,_ordsources38_h30⟩))
theorem ordSrc382_ok : ordSrc382.check ordTable = true := ordCheck_of_fast ordSrc382 (by decide +kernel)

end MartonPFR.CertInner
