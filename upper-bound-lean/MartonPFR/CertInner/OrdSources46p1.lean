module

public import MartonPFR.CertInner.OrdSources46Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc461 : OrdinarySource := .rule 236 0 (.sub ⟨_ordsources46_h17,_ordsources46_h18,_ordsources46_h19,_ordsources46_h20,_ordsources46_h21,_ordsources46_h22,_ordsources46_h23,_ordsources46_h24⟩ (.column 561 0 false ⟨236,_ordsources46_h17,_ordsources46_h25,_ordsources46_h18,_ordsources46_h18,_ordsources46_h26,_ordsources46_h26⟩) (.column 561 0 false ⟨236,_ordsources46_h18,_ordsources46_h27,_ordsources46_h18,_ordsources46_h18,_ordsources46_h26,_ordsources46_h26⟩) (.column 523 0 false ⟨236,_ordsources46_h19,_ordsources46_h28,_ordsources46_h29,_ordsources46_h29,_ordsources46_h30,_ordsources46_h30⟩) (.column 557 0 false ⟨236,_ordsources46_h20,_ordsources46_h31,_ordsources46_h20,_ordsources46_h20,_ordsources46_h32,_ordsources46_h32⟩))
theorem ordSrc461_ok : ordSrc461.check ordTable = true := ordCheck_of_fast ordSrc461 (by decide +kernel)

end MartonPFR.CertInner
