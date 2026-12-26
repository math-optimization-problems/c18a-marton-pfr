module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources40p7

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc392 : OrdinarySource := .rule 164 0 (.sub ⟨_ordsources39_h30,_ordsources39_h31,_ordsources39_h32,_ordsources39_h21,_ordsources39_h33,_ordsources39_h34,_ordsources39_h35,_ordsources39_h36⟩ (.column 484 0 false ⟨164,_ordsources39_h30,_ordsources39_h37,_ordsources39_h31,_ordsources39_h31,_ordsources39_h38,_ordsources39_h38⟩) (.column 484 0 false ⟨164,_ordsources39_h31,_ordsources39_h39,_ordsources39_h31,_ordsources39_h31,_ordsources39_h38,_ordsources39_h38⟩) (.column 481 0 false ⟨164,_ordsources39_h32,_ordsources39_h40,_ordsources39_h4,_ordsources39_h4,_ordsources39_h18,_ordsources39_h18⟩) (.column 477 0 false ⟨164,_ordsources39_h21,_ordsources39_h28,_ordsources39_h21,_ordsources39_h21,_ordsources39_h29,_ordsources39_h29⟩))
theorem ordSrc392_ok : ordSrc392.check ordTable = true := ordCheck_of_fast ordSrc392 (by decide +kernel)

end MartonPFR.CertInner
