module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources38p9

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc383 : OrdinarySource := .rule 148 0 (.sub ⟨_ordsources38_h31,_ordsources38_h20,_ordsources38_h32,_ordsources38_h33,_ordsources38_h34,_ordsources38_h35,_ordsources38_h36,_ordsources38_h37⟩ (.column 465 0 false ⟨148,_ordsources38_h31,_ordsources38_h38,_ordsources38_h20,_ordsources38_h20,_ordsources38_h30,_ordsources38_h30⟩) (.column 465 0 false ⟨148,_ordsources38_h20,_ordsources38_h29,_ordsources38_h20,_ordsources38_h20,_ordsources38_h30,_ordsources38_h30⟩) (.column 462 0 false ⟨148,_ordsources38_h32,_ordsources38_h39,_ordsources38_h18,_ordsources38_h18,_ordsources38_h27,_ordsources38_h27⟩) (.column 466 0 false ⟨148,_ordsources38_h33,_ordsources38_h40,_ordsources38_h33,_ordsources38_h33,_ordsources38_h41,_ordsources38_h41⟩))
theorem ordSrc383_ok : ordSrc383.check ordTable = true := ordCheck_of_fast ordSrc383 (by decide +kernel)

end MartonPFR.CertInner
