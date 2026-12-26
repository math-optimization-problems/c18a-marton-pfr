module

public import MartonPFR.CertInner.OrdSources47Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources45p3

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc473 : OrdinarySource := .rule 241 0 (.cyclic ⟨(.column 560 0 false ⟨241,_ordsources47_h49,_ordsources47_h50,_ordsources47_h51,_ordsources47_h51,_ordsources47_h52,_ordsources47_h52⟩),(.split ⟨#[1],_ordsources47_h49,_ordsources47_h53,#[[239]],_ordsources47_h52,_ordsources47_h54,_ordsources47_h55⟩ 1 (.singleton 0) (.column 560 0 false ⟨241,_ordsources47_h49,_ordsources47_h50,_ordsources47_h51,_ordsources47_h51,_ordsources47_h52,_ordsources47_h52⟩)),1,_ordsources47_h56,_ordsources47_h56⟩ ⟨(.column 560 0 false ⟨241,_ordsources47_h49,_ordsources47_h50,_ordsources47_h51,_ordsources47_h51,_ordsources47_h52,_ordsources47_h52⟩),(.column 554 0 false ⟨241,_ordsources47_h57,_ordsources47_h58,_ordsources47_h57,_ordsources47_h57,_ordsources47_h56,_ordsources47_h56⟩),1766847064778384329583297500742918515827483896875618958121606201292619777,_ordsources47_h59,_ordsources47_h60⟩ ⟨(.column 560 0 false ⟨241,_ordsources47_h49,_ordsources47_h50,_ordsources47_h51,_ordsources47_h51,_ordsources47_h52,_ordsources47_h52⟩),(.singletons _ordsources47_h61),1766847064778384329583297500742918515827483896875618958121606201292619776,_ordsources47_h59,_ordsources47_h60⟩ ⟨(.singletons _ordsources47_h61),(.singletons _ordsources47_h62),1,_ordsources47_h63,_ordsources47_h63⟩ (.trim ⟨(.singletons _ordsources47_h61),(.singletons _ordsources47_h62),1,_ordsources47_h63,_ordsources47_h63⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources47_h64,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources47_h59 _ordsources47_h60)
theorem ordSrc473_ok : ordSrc473.check ordTable = true := ordCheck_of_fast ordSrc473 (by decide +kernel)

end MartonPFR.CertInner
