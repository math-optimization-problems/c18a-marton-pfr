module

public import MartonPFR.CertInner.OrdSources44Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p5

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc446 : OrdinarySource := .rule 250 0 (.sub ⟨_ordsources44_h73,_ordsources44_h74,_ordsources44_h75,_ordsources44_h36,_ordsources44_h76,_ordsources44_h77,_ordsources44_h78,_ordsources44_h79⟩ (.column 552 0 false ⟨250,_ordsources44_h73,_ordsources44_h80,_ordsources44_h74,_ordsources44_h74,_ordsources44_h81,_ordsources44_h81⟩) (.column 552 0 false ⟨250,_ordsources44_h74,_ordsources44_h82,_ordsources44_h74,_ordsources44_h74,_ordsources44_h81,_ordsources44_h81⟩) (.column 546 0 false ⟨250,_ordsources44_h75,_ordsources44_h83,_ordsources44_h34,_ordsources44_h34,_ordsources44_h42,_ordsources44_h42⟩) (.column 548 0 false ⟨250,_ordsources44_h36,_ordsources44_h47,_ordsources44_h36,_ordsources44_h36,_ordsources44_h48,_ordsources44_h48⟩))
theorem ordSrc446_ok : ordSrc446.check ordTable = true := ordCheck_of_fast ordSrc446 (by decide +kernel)

end MartonPFR.CertInner
