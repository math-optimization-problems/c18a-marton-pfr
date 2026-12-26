module

public import MartonPFR.CertInner.OrdSources45Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources46p1

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc456 : OrdinarySource := .rule 227 0 (.sub ⟨_ordsources45_h68,_ordsources45_h69,_ordsources45_h70,_ordsources45_h71,_ordsources45_h72,_ordsources45_h73,_ordsources45_h74,_ordsources45_h75⟩ (.column 542 0 false ⟨227,_ordsources45_h68,_ordsources45_h76,_ordsources45_h69,_ordsources45_h69,_ordsources45_h77,_ordsources45_h77⟩) (.column 542 0 false ⟨227,_ordsources45_h69,_ordsources45_h78,_ordsources45_h69,_ordsources45_h69,_ordsources45_h77,_ordsources45_h77⟩) (.column 537 0 false ⟨227,_ordsources45_h70,_ordsources45_h79,_ordsources45_h80,_ordsources45_h80,_ordsources45_h81,_ordsources45_h81⟩) (.column 524 0 false ⟨227,_ordsources45_h71,_ordsources45_h82,_ordsources45_h71,_ordsources45_h71,_ordsources45_h83,_ordsources45_h83⟩))
theorem ordSrc456_ok : ordSrc456.check ordTable = true := ordCheck_of_fast ordSrc456 (by decide +kernel)

end MartonPFR.CertInner
