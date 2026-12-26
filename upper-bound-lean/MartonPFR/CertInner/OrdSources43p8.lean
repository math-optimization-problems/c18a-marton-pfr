module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p9

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc438 : OrdinarySource := .rule 228 0 (.sub ⟨_ordsources43_h124,_ordsources43_h102,_ordsources43_h125,_ordsources43_h126,_ordsources43_h127,_ordsources43_h128,_ordsources43_h129,_ordsources43_h130⟩ (.column 540 0 false ⟨228,_ordsources43_h124,_ordsources43_h131,_ordsources43_h102,_ordsources43_h102,_ordsources43_h110,_ordsources43_h110⟩) (.column 540 0 false ⟨228,_ordsources43_h102,_ordsources43_h109,_ordsources43_h102,_ordsources43_h102,_ordsources43_h110,_ordsources43_h110⟩) (.column 534 0 false ⟨228,_ordsources43_h125,_ordsources43_h132,_ordsources43_h4,_ordsources43_h4,_ordsources43_h16,_ordsources43_h16⟩) (.column 523 0 false ⟨228,_ordsources43_h126,_ordsources43_h133,_ordsources43_h126,_ordsources43_h126,_ordsources43_h134,_ordsources43_h134⟩))
theorem ordSrc438_ok : ordSrc438.check ordTable = true := ordCheck_of_fast ordSrc438 (by decide +kernel)

end MartonPFR.CertInner
