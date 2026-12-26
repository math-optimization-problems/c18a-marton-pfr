module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources40s

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc444 : OrdinarySource := .rule 251 0 (.sub ⟨_ordsources44_h49,_ordsources44_h36,_ordsources44_h50,_ordsources44_h51,_ordsources44_h52,_ordsources44_h53,_ordsources44_h54,_ordsources44_h55⟩ (.column 548 0 false ⟨251,_ordsources44_h49,_ordsources44_h56,_ordsources44_h36,_ordsources44_h36,_ordsources44_h48,_ordsources44_h48⟩) (.column 548 0 false ⟨251,_ordsources44_h36,_ordsources44_h47,_ordsources44_h36,_ordsources44_h36,_ordsources44_h48,_ordsources44_h48⟩) (.column 549 0 false ⟨251,_ordsources44_h50,_ordsources44_h57,_ordsources44_h58,_ordsources44_h58,_ordsources44_h59,_ordsources44_h59⟩) (.column 550 0 false ⟨251,_ordsources44_h51,_ordsources44_h60,_ordsources44_h51,_ordsources44_h51,_ordsources44_h61,_ordsources44_h61⟩))
theorem ordSrc444_ok : ordSrc444.check ordTable = true := ordCheck_of_fast ordSrc444 (by decide +kernel)

end MartonPFR.CertInner
