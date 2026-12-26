module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45p7

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc441 : OrdinarySource := .rule 228 0 (.sub ⟨_ordsources44_h17,_ordsources44_h18,_ordsources44_h19,_ordsources44_h20,_ordsources44_h21,_ordsources44_h22,_ordsources44_h23,_ordsources44_h24⟩ (.column 545 0 false ⟨228,_ordsources44_h17,_ordsources44_h25,_ordsources44_h18,_ordsources44_h18,_ordsources44_h26,_ordsources44_h26⟩) (.column 545 0 false ⟨228,_ordsources44_h18,_ordsources44_h27,_ordsources44_h18,_ordsources44_h18,_ordsources44_h26,_ordsources44_h26⟩) (.column 540 0 false ⟨228,_ordsources44_h19,_ordsources44_h28,_ordsources44_h29,_ordsources44_h29,_ordsources44_h30,_ordsources44_h30⟩) (.column 523 0 false ⟨228,_ordsources44_h20,_ordsources44_h31,_ordsources44_h20,_ordsources44_h20,_ordsources44_h32,_ordsources44_h32⟩))
theorem ordSrc441_ok : ordSrc441.check ordTable = true := ordCheck_of_fast ordSrc441 (by decide +kernel)

end MartonPFR.CertInner
