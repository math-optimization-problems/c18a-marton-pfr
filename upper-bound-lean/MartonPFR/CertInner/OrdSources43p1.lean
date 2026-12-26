module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45p0

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc431 : OrdinarySource := .rule 229 0 (.sub ⟨_ordsources43_h17,_ordsources43_h18,_ordsources43_h19,_ordsources43_h20,_ordsources43_h21,_ordsources43_h22,_ordsources43_h23,_ordsources43_h24⟩ (.column 524 0 false ⟨229,_ordsources43_h17,_ordsources43_h25,_ordsources43_h18,_ordsources43_h18,_ordsources43_h26,_ordsources43_h26⟩) (.column 524 0 false ⟨229,_ordsources43_h18,_ordsources43_h27,_ordsources43_h18,_ordsources43_h18,_ordsources43_h26,_ordsources43_h26⟩) (.column 537 0 false ⟨229,_ordsources43_h19,_ordsources43_h28,_ordsources43_h29,_ordsources43_h29,_ordsources43_h30,_ordsources43_h30⟩) (.column 525 0 false ⟨229,_ordsources43_h20,_ordsources43_h31,_ordsources43_h20,_ordsources43_h20,_ordsources43_h32,_ordsources43_h32⟩))
theorem ordSrc431_ok : ordSrc431.check ordTable = true := ordCheck_of_fast ordSrc431 (by decide +kernel)

end MartonPFR.CertInner
