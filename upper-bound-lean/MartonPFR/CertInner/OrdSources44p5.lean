module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p7

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc445 : OrdinarySource := .rule 253 0 (.sub ⟨_ordsources44_h62,_ordsources44_h51,_ordsources44_h63,_ordsources44_h64,_ordsources44_h65,_ordsources44_h66,_ordsources44_h67,_ordsources44_h68⟩ (.column 550 0 false ⟨253,_ordsources44_h62,_ordsources44_h69,_ordsources44_h51,_ordsources44_h51,_ordsources44_h61,_ordsources44_h61⟩) (.column 550 0 false ⟨253,_ordsources44_h51,_ordsources44_h60,_ordsources44_h51,_ordsources44_h51,_ordsources44_h61,_ordsources44_h61⟩) (.column 549 0 false ⟨253,_ordsources44_h63,_ordsources44_h70,_ordsources44_h58,_ordsources44_h58,_ordsources44_h59,_ordsources44_h59⟩) (.column 551 0 false ⟨253,_ordsources44_h64,_ordsources44_h71,_ordsources44_h64,_ordsources44_h64,_ordsources44_h72,_ordsources44_h72⟩))
theorem ordSrc445_ok : ordSrc445.check ordTable = true := ordCheck_of_fast ordSrc445 (by decide +kernel)

end MartonPFR.CertInner
