module

public import MartonPFR.CertInner.OrdSources41Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45p4

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc416 : OrdinarySource := .rule 196 0 (.sub ⟨_ordsources41_h17,_ordsources41_h18,_ordsources41_h19,_ordsources41_h2,_ordsources41_h20,_ordsources41_h21,_ordsources41_h22,_ordsources41_h23⟩ (.column 516 0 false ⟨196,_ordsources41_h17,_ordsources41_h24,_ordsources41_h18,_ordsources41_h18,_ordsources41_h25,_ordsources41_h25⟩) (.column 516 0 false ⟨196,_ordsources41_h18,_ordsources41_h26,_ordsources41_h18,_ordsources41_h18,_ordsources41_h25,_ordsources41_h25⟩) (.column 492 0 false ⟨196,_ordsources41_h19,_ordsources41_h27,_ordsources41_h28,_ordsources41_h28,_ordsources41_h29,_ordsources41_h29⟩) (.column 510 0 false ⟨196,_ordsources41_h2,_ordsources41_h11,_ordsources41_h2,_ordsources41_h2,_ordsources41_h10,_ordsources41_h10⟩))
theorem ordSrc416_ok : ordSrc416.check ordTable = true := ordCheck_of_fast ordSrc416 (by decide +kernel)

end MartonPFR.CertInner
