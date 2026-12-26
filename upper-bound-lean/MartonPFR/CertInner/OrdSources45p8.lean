module

public import MartonPFR.CertInner.OrdSources45Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p5

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc458 : OrdinarySource := .rule 214 0 (.sub ⟨_ordsources45_h97,_ordsources45_h98,_ordsources45_h99,_ordsources45_h100,_ordsources45_h101,_ordsources45_h102,_ordsources45_h103,_ordsources45_h104⟩ (.column 544 0 false ⟨214,_ordsources45_h97,_ordsources45_h105,_ordsources45_h98,_ordsources45_h98,_ordsources45_h106,_ordsources45_h106⟩) (.column 544 0 false ⟨214,_ordsources45_h98,_ordsources45_h107,_ordsources45_h98,_ordsources45_h98,_ordsources45_h106,_ordsources45_h106⟩) (.column 534 0 false ⟨214,_ordsources45_h99,_ordsources45_h108,_ordsources45_h109,_ordsources45_h109,_ordsources45_h110,_ordsources45_h110⟩) (.column 535 0 false ⟨214,_ordsources45_h100,_ordsources45_h111,_ordsources45_h100,_ordsources45_h100,_ordsources45_h112,_ordsources45_h112⟩))
theorem ordSrc458_ok : ordSrc458.check ordTable = true := ordCheck_of_fast ordSrc458 (by decide +kernel)

end MartonPFR.CertInner
