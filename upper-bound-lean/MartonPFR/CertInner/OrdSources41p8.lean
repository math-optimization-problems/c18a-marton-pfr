module

public import MartonPFR.CertInner.OrdSources41Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p7

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc418 : OrdinarySource := .rule 196 0 (.sub ⟨_ordsources41_h30,_ordsources41_h31,_ordsources41_h32,_ordsources41_h2,_ordsources41_h33,_ordsources41_h34,_ordsources41_h35,_ordsources41_h36⟩ (.column 520 0 false ⟨196,_ordsources41_h30,_ordsources41_h37,_ordsources41_h31,_ordsources41_h31,_ordsources41_h38,_ordsources41_h38⟩) (.column 520 0 false ⟨196,_ordsources41_h31,_ordsources41_h39,_ordsources41_h31,_ordsources41_h31,_ordsources41_h38,_ordsources41_h38⟩) (.column 516 0 false ⟨196,_ordsources41_h32,_ordsources41_h40,_ordsources41_h18,_ordsources41_h18,_ordsources41_h25,_ordsources41_h25⟩) (.column 510 0 false ⟨196,_ordsources41_h2,_ordsources41_h11,_ordsources41_h2,_ordsources41_h2,_ordsources41_h10,_ordsources41_h10⟩))
theorem ordSrc418_ok : ordSrc418.check ordTable = true := ordCheck_of_fast ordSrc418 (by decide +kernel)

end MartonPFR.CertInner
