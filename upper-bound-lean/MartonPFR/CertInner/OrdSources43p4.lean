module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources41p1

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc434 : OrdinarySource := .rule 188 0 (.sub ⟨_ordsources43_h68,_ordsources43_h69,_ordsources43_h70,_ordsources43_h71,_ordsources43_h72,_ordsources43_h73,_ordsources43_h74,_ordsources43_h75⟩ (.column 526 0 false ⟨188,_ordsources43_h68,_ordsources43_h76,_ordsources43_h69,_ordsources43_h69,_ordsources43_h77,_ordsources43_h77⟩) (.column 526 0 false ⟨188,_ordsources43_h69,_ordsources43_h78,_ordsources43_h69,_ordsources43_h69,_ordsources43_h77,_ordsources43_h77⟩) (.column 492 0 false ⟨188,_ordsources43_h70,_ordsources43_h79,_ordsources43_h80,_ordsources43_h80,_ordsources43_h81,_ordsources43_h81⟩) (.column 516 0 false ⟨188,_ordsources43_h71,_ordsources43_h82,_ordsources43_h71,_ordsources43_h71,_ordsources43_h83,_ordsources43_h83⟩))
theorem ordSrc434_ok : ordSrc434.check ordTable = true := ordCheck_of_fast ordSrc434 (by decide +kernel)

end MartonPFR.CertInner
