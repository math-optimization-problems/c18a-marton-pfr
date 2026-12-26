module

public import MartonPFR.CertInner.OrdSources46Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p3

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc469 : OrdinarySource := .rule 209 0 (.cyclic ⟨(.column 538 0 false ⟨209,_ordsources46_h94,_ordsources46_h95,_ordsources46_h96,_ordsources46_h96,_ordsources46_h97,_ordsources46_h97⟩),(.split ⟨#[1],_ordsources46_h94,_ordsources46_h98,#[[207]],_ordsources46_h97,_ordsources46_h99,_ordsources46_h100⟩ 1 (.singleton 0) (.column 538 0 false ⟨209,_ordsources46_h94,_ordsources46_h95,_ordsources46_h96,_ordsources46_h96,_ordsources46_h97,_ordsources46_h97⟩)),1,_ordsources46_h101,_ordsources46_h101⟩ ⟨(.column 538 0 false ⟨209,_ordsources46_h94,_ordsources46_h95,_ordsources46_h96,_ordsources46_h96,_ordsources46_h97,_ordsources46_h97⟩),(.column 532 0 false ⟨209,_ordsources46_h102,_ordsources46_h103,_ordsources46_h102,_ordsources46_h102,_ordsources46_h101,_ordsources46_h101⟩),411376139330301510538742295639337626245683966408394965837152257,_ordsources46_h104,_ordsources46_h105⟩ ⟨(.column 538 0 false ⟨209,_ordsources46_h94,_ordsources46_h95,_ordsources46_h96,_ordsources46_h96,_ordsources46_h97,_ordsources46_h97⟩),(.singletons _ordsources46_h106),411376139330301510538742295639337626245683966408394965837152256,_ordsources46_h104,_ordsources46_h105⟩ ⟨(.singletons _ordsources46_h106),(.singletons _ordsources46_h107),1,_ordsources46_h108,_ordsources46_h108⟩ (.trim ⟨(.singletons _ordsources46_h106),(.singletons _ordsources46_h107),1,_ordsources46_h108,_ordsources46_h108⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources46_h109,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources46_h104 _ordsources46_h105)
theorem ordSrc469_ok : ordSrc469.check ordTable = true := ordCheck_of_fast ordSrc469 (by decide +kernel)

end MartonPFR.CertInner
