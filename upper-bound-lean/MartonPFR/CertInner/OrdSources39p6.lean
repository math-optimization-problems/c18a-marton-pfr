module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc396 : OrdinarySource := .rule 170 0 (.sub ⟨_ordsources39_h57,_ordsources39_h58,_ordsources39_h59,_ordsources39_h60,_ordsources39_h61,_ordsources39_h62,_ordsources39_h63,_ordsources39_h64⟩ (.column 479 0 false ⟨170,_ordsources39_h57,_ordsources39_h65,_ordsources39_h58,_ordsources39_h58,_ordsources39_h66,_ordsources39_h66⟩) (.column 479 0 false ⟨170,_ordsources39_h58,_ordsources39_h67,_ordsources39_h58,_ordsources39_h58,_ordsources39_h66,_ordsources39_h66⟩) (.column 478 0 false ⟨170,_ordsources39_h59,_ordsources39_h68,_ordsources39_h69,_ordsources39_h69,_ordsources39_h70,_ordsources39_h70⟩) (.column 491 0 false ⟨170,_ordsources39_h60,_ordsources39_h71,_ordsources39_h60,_ordsources39_h60,_ordsources39_h72,_ordsources39_h72⟩))
theorem ordSrc396_ok : ordSrc396.check ordTable = true := ordCheck_of_fast ordSrc396 (by decide +kernel)

end MartonPFR.CertInner
