module

public import MartonPFR.CertInner.OrdSources42Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources42p7

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc424 : OrdinarySource := .rule 202 0 (.sub ⟨_ordsources42_h49,_ordsources42_h50,_ordsources42_h51,_ordsources42_h52,_ordsources42_h53,_ordsources42_h54,_ordsources42_h55,_ordsources42_h56⟩ (.column 512 0 false ⟨202,_ordsources42_h49,_ordsources42_h57,_ordsources42_h50,_ordsources42_h50,_ordsources42_h58,_ordsources42_h58⟩) (.column 512 0 false ⟨202,_ordsources42_h50,_ordsources42_h59,_ordsources42_h50,_ordsources42_h50,_ordsources42_h58,_ordsources42_h58⟩) (.column 511 0 false ⟨202,_ordsources42_h51,_ordsources42_h60,_ordsources42_h61,_ordsources42_h61,_ordsources42_h62,_ordsources42_h62⟩) (.column 528 0 false ⟨202,_ordsources42_h52,_ordsources42_h63,_ordsources42_h52,_ordsources42_h52,_ordsources42_h64,_ordsources42_h64⟩))
theorem ordSrc424_ok : ordSrc424.check ordTable = true := ordCheck_of_fast ordSrc424 (by decide +kernel)

end MartonPFR.CertInner
