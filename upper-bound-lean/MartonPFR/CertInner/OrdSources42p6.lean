module

public import MartonPFR.CertInner.OrdSources42Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources44p1

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc426 : OrdinarySource := .rule 230 0 (.sub ⟨_ordsources42_h65,_ordsources42_h20,_ordsources42_h66,_ordsources42_h67,_ordsources42_h68,_ordsources42_h69,_ordsources42_h70,_ordsources42_h71⟩ (.column 525 0 false ⟨230,_ordsources42_h65,_ordsources42_h72,_ordsources42_h20,_ordsources42_h20,_ordsources42_h32,_ordsources42_h32⟩) (.column 525 0 false ⟨230,_ordsources42_h20,_ordsources42_h31,_ordsources42_h20,_ordsources42_h20,_ordsources42_h32,_ordsources42_h32⟩) (.column 523 0 false ⟨230,_ordsources42_h66,_ordsources42_h73,_ordsources42_h18,_ordsources42_h18,_ordsources42_h26,_ordsources42_h26⟩) (.column 530 0 false ⟨230,_ordsources42_h67,_ordsources42_h74,_ordsources42_h67,_ordsources42_h67,_ordsources42_h75,_ordsources42_h75⟩))
theorem ordSrc426_ok : ordSrc426.check ordTable = true := ordCheck_of_fast ordSrc426 (by decide +kernel)

end MartonPFR.CertInner
