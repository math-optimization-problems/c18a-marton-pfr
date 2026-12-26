module

public import MartonPFR.CertInner.OrdSources40Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources47p0

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc409 : OrdinarySource := .rule 129 0 (.cyclic ⟨(.column 444 0 false ⟨129,_ordsources40_h57,_ordsources40_h58,_ordsources40_h59,_ordsources40_h59,_ordsources40_h60,_ordsources40_h60⟩),(.split ⟨#[1],_ordsources40_h57,_ordsources40_h61,#[[127]],_ordsources40_h60,_ordsources40_h62,_ordsources40_h63⟩ 1 (.singleton 0) (.column 444 0 false ⟨129,_ordsources40_h57,_ordsources40_h58,_ordsources40_h59,_ordsources40_h59,_ordsources40_h60,_ordsources40_h60⟩)),1,_ordsources40_h64,_ordsources40_h64⟩ ⟨(.column 444 0 false ⟨129,_ordsources40_h57,_ordsources40_h58,_ordsources40_h59,_ordsources40_h59,_ordsources40_h60,_ordsources40_h60⟩),(.column 434 0 false ⟨129,_ordsources40_h65,_ordsources40_h66,_ordsources40_h65,_ordsources40_h65,_ordsources40_h64,_ordsources40_h64⟩),340282366920938463463374607431768211457,_ordsources40_h67,_ordsources40_h68⟩ ⟨(.column 444 0 false ⟨129,_ordsources40_h57,_ordsources40_h58,_ordsources40_h59,_ordsources40_h59,_ordsources40_h60,_ordsources40_h60⟩),(.singletons _ordsources40_h69),340282366920938463463374607431768211456,_ordsources40_h67,_ordsources40_h68⟩ ⟨(.singletons _ordsources40_h69),(.singletons _ordsources40_h70),1,_ordsources40_h71,_ordsources40_h71⟩ (.trim ⟨(.singletons _ordsources40_h69),(.singletons _ordsources40_h70),1,_ordsources40_h71,_ordsources40_h71⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources40_h72,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources40_h67 _ordsources40_h68)
theorem ordSrc409_ok : ordSrc409.check ordTable = true := ordCheck_of_fast ordSrc409 (by decide +kernel)

end MartonPFR.CertInner
