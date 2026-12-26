module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources39p6

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc391 : OrdinarySource := .rule 164 0 (.sub ⟨_ordsources39_h19,_ordsources39_h4,_ordsources39_h20,_ordsources39_h21,_ordsources39_h22,_ordsources39_h23,_ordsources39_h24,_ordsources39_h25⟩ (.column 481 0 false ⟨164,_ordsources39_h19,_ordsources39_h26,_ordsources39_h4,_ordsources39_h4,_ordsources39_h18,_ordsources39_h18⟩) (.column 481 0 false ⟨164,_ordsources39_h4,_ordsources39_h17,_ordsources39_h4,_ordsources39_h4,_ordsources39_h18,_ordsources39_h18⟩) (.column 466 0 false ⟨164,_ordsources39_h20,_ordsources39_h27,_ordsources39_h2,_ordsources39_h2,_ordsources39_h13,_ordsources39_h13⟩) (.column 477 0 false ⟨164,_ordsources39_h21,_ordsources39_h28,_ordsources39_h21,_ordsources39_h21,_ordsources39_h29,_ordsources39_h29⟩))
theorem ordSrc391_ok : ordSrc391.check ordTable = true := ordCheck_of_fast ordSrc391 (by decide +kernel)

end MartonPFR.CertInner
