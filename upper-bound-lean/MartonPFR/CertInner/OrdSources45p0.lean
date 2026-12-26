module

public import MartonPFR.CertInner.OrdSources45Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p9

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc450 : OrdinarySource := .rule 244 0 (.sub ⟨_ordsources45_h1,_ordsources45_h2,_ordsources45_h3,_ordsources45_h4,_ordsources45_h5,_ordsources45_h6,_ordsources45_h7,_ordsources45_h8⟩ (.column 557 0 false ⟨244,_ordsources45_h1,_ordsources45_h9,_ordsources45_h2,_ordsources45_h2,_ordsources45_h10,_ordsources45_h10⟩) (.column 557 0 false ⟨244,_ordsources45_h2,_ordsources45_h11,_ordsources45_h2,_ordsources45_h2,_ordsources45_h10,_ordsources45_h10⟩) (.column 523 0 false ⟨244,_ordsources45_h3,_ordsources45_h12,_ordsources45_h13,_ordsources45_h13,_ordsources45_h14,_ordsources45_h14⟩) (.column 556 0 false ⟨244,_ordsources45_h4,_ordsources45_h15,_ordsources45_h4,_ordsources45_h4,_ordsources45_h16,_ordsources45_h16⟩))
theorem ordSrc450_ok : ordSrc450.check ordTable = true := ordCheck_of_fast ordSrc450 (by decide +kernel)

end MartonPFR.CertInner
