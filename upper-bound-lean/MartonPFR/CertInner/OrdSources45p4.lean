module

public import MartonPFR.CertInner.OrdSources45Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p2

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc454 : OrdinarySource := .rule 204 0 (.sub ⟨_ordsources45_h52,_ordsources45_h53,_ordsources45_h54,_ordsources45_h55,_ordsources45_h56,_ordsources45_h57,_ordsources45_h58,_ordsources45_h59⟩ (.column 541 0 false ⟨204,_ordsources45_h52,_ordsources45_h60,_ordsources45_h53,_ordsources45_h53,_ordsources45_h61,_ordsources45_h61⟩) (.column 541 0 false ⟨204,_ordsources45_h53,_ordsources45_h62,_ordsources45_h53,_ordsources45_h53,_ordsources45_h61,_ordsources45_h61⟩) (.column 510 0 false ⟨204,_ordsources45_h54,_ordsources45_h63,_ordsources45_h64,_ordsources45_h64,_ordsources45_h65,_ordsources45_h65⟩) (.column 536 0 false ⟨204,_ordsources45_h55,_ordsources45_h66,_ordsources45_h55,_ordsources45_h55,_ordsources45_h67,_ordsources45_h67⟩))
theorem ordSrc454_ok : ordSrc454.check ordTable = true := ordCheck_of_fast ordSrc454 (by decide +kernel)

end MartonPFR.CertInner
