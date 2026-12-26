module

public import MartonPFR.CertInner.OrdSources45Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources46p0

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc452 : OrdinarySource := .rule 244 0 (.sub ⟨_ordsources45_h17,_ordsources45_h18,_ordsources45_h19,_ordsources45_h4,_ordsources45_h20,_ordsources45_h21,_ordsources45_h22,_ordsources45_h23⟩ (.column 560 0 false ⟨244,_ordsources45_h17,_ordsources45_h24,_ordsources45_h18,_ordsources45_h18,_ordsources45_h25,_ordsources45_h25⟩) (.column 560 0 false ⟨244,_ordsources45_h18,_ordsources45_h26,_ordsources45_h18,_ordsources45_h18,_ordsources45_h25,_ordsources45_h25⟩) (.column 557 0 false ⟨244,_ordsources45_h19,_ordsources45_h27,_ordsources45_h2,_ordsources45_h2,_ordsources45_h10,_ordsources45_h10⟩) (.column 556 0 false ⟨244,_ordsources45_h4,_ordsources45_h15,_ordsources45_h4,_ordsources45_h4,_ordsources45_h16,_ordsources45_h16⟩))
theorem ordSrc452_ok : ordSrc452.check ordTable = true := ordCheck_of_fast ordSrc452 (by decide +kernel)

end MartonPFR.CertInner
