module

public import MartonPFR.CertInner.OrdSources42Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p3

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc427 : OrdinarySource := .rule 211 0 (.sub ⟨_ordsources42_h76,_ordsources42_h77,_ordsources42_h78,_ordsources42_h79,_ordsources42_h80,_ordsources42_h81,_ordsources42_h82,_ordsources42_h83⟩ (.column 531 0 false ⟨211,_ordsources42_h76,_ordsources42_h84,_ordsources42_h77,_ordsources42_h77,_ordsources42_h85,_ordsources42_h85⟩) (.column 531 0 false ⟨211,_ordsources42_h77,_ordsources42_h86,_ordsources42_h77,_ordsources42_h77,_ordsources42_h85,_ordsources42_h85⟩) (.column 532 0 false ⟨211,_ordsources42_h78,_ordsources42_h87,_ordsources42_h88,_ordsources42_h88,_ordsources42_h89,_ordsources42_h89⟩) (.column 533 0 false ⟨211,_ordsources42_h79,_ordsources42_h90,_ordsources42_h79,_ordsources42_h79,_ordsources42_h91,_ordsources42_h91⟩))
theorem ordSrc427_ok : ordSrc427.check ordTable = true := ordCheck_of_fast ordSrc427 (by decide +kernel)

end MartonPFR.CertInner
