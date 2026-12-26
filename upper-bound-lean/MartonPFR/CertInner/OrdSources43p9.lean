module

public import MartonPFR.CertInner.OrdSources43Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45p2

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc439 : OrdinarySource := .rule 234 0 (.sub ⟨_ordsources43_h135,_ordsources43_h136,_ordsources43_h137,_ordsources43_h138,_ordsources43_h139,_ordsources43_h140,_ordsources43_h141,_ordsources43_h142⟩ (.column 530 0 false ⟨234,_ordsources43_h135,_ordsources43_h143,_ordsources43_h136,_ordsources43_h136,_ordsources43_h144,_ordsources43_h144⟩) (.column 530 0 false ⟨234,_ordsources43_h136,_ordsources43_h145,_ordsources43_h136,_ordsources43_h136,_ordsources43_h144,_ordsources43_h144⟩) (.column 542 0 false ⟨234,_ordsources43_h137,_ordsources43_h146,_ordsources43_h147,_ordsources43_h147,_ordsources43_h148,_ordsources43_h148⟩) (.column 543 0 false ⟨234,_ordsources43_h138,_ordsources43_h149,_ordsources43_h138,_ordsources43_h138,_ordsources43_h150,_ordsources43_h150⟩))
theorem ordSrc439_ok : ordSrc439.check ordTable = true := ordCheck_of_fast ordSrc439 (by decide +kernel)

end MartonPFR.CertInner
