module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p9

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc447 : OrdinarySource := .rule 253 0 (.sub ⟨_ordsources44_h84,_ordsources44_h85,_ordsources44_h86,_ordsources44_h64,_ordsources44_h87,_ordsources44_h88,_ordsources44_h89,_ordsources44_h90⟩ (.column 553 0 false ⟨253,_ordsources44_h84,_ordsources44_h91,_ordsources44_h85,_ordsources44_h85,_ordsources44_h92,_ordsources44_h92⟩) (.column 553 0 false ⟨253,_ordsources44_h85,_ordsources44_h93,_ordsources44_h85,_ordsources44_h85,_ordsources44_h92,_ordsources44_h92⟩) (.column 550 0 false ⟨253,_ordsources44_h86,_ordsources44_h94,_ordsources44_h51,_ordsources44_h51,_ordsources44_h61,_ordsources44_h61⟩) (.column 551 0 false ⟨253,_ordsources44_h64,_ordsources44_h71,_ordsources44_h64,_ordsources44_h64,_ordsources44_h72,_ordsources44_h72⟩))
theorem ordSrc447_ok : ordSrc447.check ordTable = true := ordCheck_of_fast ordSrc447 (by decide +kernel)

end MartonPFR.CertInner
