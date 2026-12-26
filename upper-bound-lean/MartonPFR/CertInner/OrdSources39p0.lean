module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p2

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc390 : OrdinarySource := .rule 156 0 (.sub ⟨_ordsources39_h1,_ordsources39_h2,_ordsources39_h3,_ordsources39_h4,_ordsources39_h5,_ordsources39_h6,_ordsources39_h7,_ordsources39_h8⟩ (.column 480 0 false ⟨156,_ordsources39_h1,_ordsources39_h9,_ordsources39_h10,_ordsources39_h10,_ordsources39_h11,_ordsources39_h11⟩) (.column 466 0 false ⟨156,_ordsources39_h2,_ordsources39_h12,_ordsources39_h2,_ordsources39_h2,_ordsources39_h13,_ordsources39_h13⟩) (.column 469 0 false ⟨156,_ordsources39_h3,_ordsources39_h14,_ordsources39_h15,_ordsources39_h15,_ordsources39_h16,_ordsources39_h16⟩) (.column 481 0 false ⟨156,_ordsources39_h4,_ordsources39_h17,_ordsources39_h4,_ordsources39_h4,_ordsources39_h18,_ordsources39_h18⟩))
theorem ordSrc390_ok : ordSrc390.check ordTable = true := ordCheck_of_fast ordSrc390 (by decide +kernel)

end MartonPFR.CertInner
