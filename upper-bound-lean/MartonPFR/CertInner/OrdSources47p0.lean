module

public import MartonPFR.CertInner.OrdSources47Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources47p2

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc470 : OrdinarySource := .rule 225 0 (.cyclic ⟨(.column 545 0 false ⟨225,_ordsources47_h1,_ordsources47_h2,_ordsources47_h3,_ordsources47_h3,_ordsources47_h4,_ordsources47_h4⟩),(.split ⟨#[1],_ordsources47_h1,_ordsources47_h5,#[[223]],_ordsources47_h4,_ordsources47_h6,_ordsources47_h7⟩ 1 (.singleton 0) (.column 545 0 false ⟨225,_ordsources47_h1,_ordsources47_h2,_ordsources47_h3,_ordsources47_h3,_ordsources47_h4,_ordsources47_h4⟩)),1,_ordsources47_h8,_ordsources47_h8⟩ ⟨(.column 545 0 false ⟨225,_ordsources47_h1,_ordsources47_h2,_ordsources47_h3,_ordsources47_h3,_ordsources47_h4,_ordsources47_h4⟩),(.column 537 0 false ⟨225,_ordsources47_h9,_ordsources47_h10,_ordsources47_h9,_ordsources47_h9,_ordsources47_h8,_ordsources47_h8⟩),26959946667150639794667015087019630673637144422540572481103610249217,_ordsources47_h11,_ordsources47_h12⟩ ⟨(.column 545 0 false ⟨225,_ordsources47_h1,_ordsources47_h2,_ordsources47_h3,_ordsources47_h3,_ordsources47_h4,_ordsources47_h4⟩),(.singletons _ordsources47_h13),26959946667150639794667015087019630673637144422540572481103610249216,_ordsources47_h11,_ordsources47_h12⟩ ⟨(.singletons _ordsources47_h13),(.singletons _ordsources47_h14),1,_ordsources47_h15,_ordsources47_h15⟩ (.trim ⟨(.singletons _ordsources47_h13),(.singletons _ordsources47_h14),1,_ordsources47_h15,_ordsources47_h15⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources47_h16,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources47_h11 _ordsources47_h12)
theorem ordSrc470_ok : ordSrc470.check ordTable = true := ordCheck_of_fast ordSrc470 (by decide +kernel)

end MartonPFR.CertInner
