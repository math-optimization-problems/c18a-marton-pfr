module

public import MartonPFR.CertInner.OrdSources41Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc411 : OrdinarySource := .rule 198 0 (.sub ⟨_ordsources41_h1,_ordsources41_h2,_ordsources41_h3,_ordsources41_h4,_ordsources41_h5,_ordsources41_h6,_ordsources41_h7,_ordsources41_h8⟩ (.column 510 0 false ⟨198,_ordsources41_h1,_ordsources41_h9,_ordsources41_h2,_ordsources41_h2,_ordsources41_h10,_ordsources41_h10⟩) (.column 510 0 false ⟨198,_ordsources41_h2,_ordsources41_h11,_ordsources41_h2,_ordsources41_h2,_ordsources41_h10,_ordsources41_h10⟩) (.column 511 0 false ⟨198,_ordsources41_h3,_ordsources41_h12,_ordsources41_h13,_ordsources41_h13,_ordsources41_h14,_ordsources41_h14⟩) (.column 512 0 false ⟨198,_ordsources41_h4,_ordsources41_h15,_ordsources41_h4,_ordsources41_h4,_ordsources41_h16,_ordsources41_h16⟩))
theorem ordSrc411_ok : ordSrc411.check ordTable = true := ordCheck_of_fast ordSrc411 (by decide +kernel)

end MartonPFR.CertInner
