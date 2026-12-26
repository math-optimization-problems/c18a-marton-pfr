module

public import MartonPFR.CertInner.OrdSources47Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources56

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc472 : OrdinarySource := .rule 253 0 (.cyclic ⟨(.column 553 0 false ⟨253,_ordsources47_h33,_ordsources47_h34,_ordsources47_h35,_ordsources47_h35,_ordsources47_h36,_ordsources47_h36⟩),(.split ⟨#[1],_ordsources47_h33,_ordsources47_h37,#[[251]],_ordsources47_h36,_ordsources47_h38,_ordsources47_h39⟩ 1 (.singleton 0) (.column 553 0 false ⟨253,_ordsources47_h33,_ordsources47_h34,_ordsources47_h35,_ordsources47_h35,_ordsources47_h36,_ordsources47_h36⟩)),1,_ordsources47_h40,_ordsources47_h40⟩ ⟨(.column 553 0 false ⟨253,_ordsources47_h33,_ordsources47_h34,_ordsources47_h35,_ordsources47_h35,_ordsources47_h36,_ordsources47_h36⟩),(.column 551 0 false ⟨253,_ordsources47_h41,_ordsources47_h42,_ordsources47_h41,_ordsources47_h41,_ordsources47_h40,_ordsources47_h40⟩),7237005577332262213973186563042994240829374041602535252466099000494570602497,_ordsources47_h43,_ordsources47_h44⟩ ⟨(.column 553 0 false ⟨253,_ordsources47_h33,_ordsources47_h34,_ordsources47_h35,_ordsources47_h35,_ordsources47_h36,_ordsources47_h36⟩),(.singletons _ordsources47_h45),7237005577332262213973186563042994240829374041602535252466099000494570602496,_ordsources47_h43,_ordsources47_h44⟩ ⟨(.singletons _ordsources47_h45),(.singletons _ordsources47_h46),1,_ordsources47_h47,_ordsources47_h47⟩ (.trim ⟨(.singletons _ordsources47_h45),(.singletons _ordsources47_h46),1,_ordsources47_h47,_ordsources47_h47⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources47_h48,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources47_h43 _ordsources47_h44)
theorem ordSrc472_ok : ordSrc472.check ordTable = true := ordCheck_of_fast ordSrc472 (by decide +kernel)

end MartonPFR.CertInner
