module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p1

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc389 : OrdinarySource := .rule 154 0 (.sub ⟨_ordsources38_h106,_ordsources38_h44,_ordsources38_h107,_ordsources38_h108,_ordsources38_h109,_ordsources38_h110,_ordsources38_h111,_ordsources38_h112⟩ (.column 470 0 false ⟨154,_ordsources38_h106,_ordsources38_h113,_ordsources38_h44,_ordsources38_h44,_ordsources38_h54,_ordsources38_h54⟩) (.column 470 0 false ⟨154,_ordsources38_h44,_ordsources38_h53,_ordsources38_h44,_ordsources38_h44,_ordsources38_h54,_ordsources38_h54⟩) (.column 469 0 false ⟨154,_ordsources38_h107,_ordsources38_h114,_ordsources38_h51,_ordsources38_h51,_ordsources38_h52,_ordsources38_h52⟩) (.column 480 0 false ⟨154,_ordsources38_h108,_ordsources38_h115,_ordsources38_h108,_ordsources38_h108,_ordsources38_h116,_ordsources38_h116⟩))
theorem ordSrc389_ok : ordSrc389.check ordTable = true := ordCheck_of_fast ordSrc389 (by decide +kernel)

end MartonPFR.CertInner
