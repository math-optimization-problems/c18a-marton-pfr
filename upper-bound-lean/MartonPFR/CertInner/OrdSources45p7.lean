module

public import MartonPFR.CertInner.OrdSources45Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources46p3

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc457 : OrdinarySource := .rule 236 0 (.sub ⟨_ordsources45_h84,_ordsources45_h85,_ordsources45_h86,_ordsources45_h2,_ordsources45_h87,_ordsources45_h88,_ordsources45_h89,_ordsources45_h90⟩ (.column 543 0 false ⟨236,_ordsources45_h84,_ordsources45_h91,_ordsources45_h85,_ordsources45_h85,_ordsources45_h92,_ordsources45_h92⟩) (.column 543 0 false ⟨236,_ordsources45_h85,_ordsources45_h93,_ordsources45_h85,_ordsources45_h85,_ordsources45_h92,_ordsources45_h92⟩) (.column 561 0 false ⟨236,_ordsources45_h86,_ordsources45_h94,_ordsources45_h95,_ordsources45_h95,_ordsources45_h96,_ordsources45_h96⟩) (.column 557 0 false ⟨236,_ordsources45_h2,_ordsources45_h11,_ordsources45_h2,_ordsources45_h2,_ordsources45_h10,_ordsources45_h10⟩))
theorem ordSrc457_ok : ordSrc457.check ordTable = true := ordCheck_of_fast ordSrc457 (by decide +kernel)

end MartonPFR.CertInner
