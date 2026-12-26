module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc393 : OrdinarySource := .rule 97 0 (.cyclic ⟨(.column 414 0 false ⟨97,_ordsources39_h41,_ordsources39_h42,_ordsources39_h43,_ordsources39_h43,_ordsources39_h44,_ordsources39_h44⟩),(.split ⟨#[1],_ordsources39_h41,_ordsources39_h45,#[[95]],_ordsources39_h44,_ordsources39_h46,_ordsources39_h47⟩ 1 (.singleton 0) (.column 414 0 false ⟨97,_ordsources39_h41,_ordsources39_h42,_ordsources39_h43,_ordsources39_h43,_ordsources39_h44,_ordsources39_h44⟩)),1,_ordsources39_h48,_ordsources39_h48⟩ ⟨(.column 414 0 false ⟨97,_ordsources39_h41,_ordsources39_h42,_ordsources39_h43,_ordsources39_h43,_ordsources39_h44,_ordsources39_h44⟩),(.column 395 0 false ⟨97,_ordsources39_h49,_ordsources39_h50,_ordsources39_h49,_ordsources39_h49,_ordsources39_h48,_ordsources39_h48⟩),79228162514264337593543950337,_ordsources39_h51,_ordsources39_h52⟩ ⟨(.column 414 0 false ⟨97,_ordsources39_h41,_ordsources39_h42,_ordsources39_h43,_ordsources39_h43,_ordsources39_h44,_ordsources39_h44⟩),(.singletons _ordsources39_h53),79228162514264337593543950336,_ordsources39_h51,_ordsources39_h52⟩ ⟨(.singletons _ordsources39_h53),(.singletons _ordsources39_h54),1,_ordsources39_h55,_ordsources39_h55⟩ (.trim ⟨(.singletons _ordsources39_h53),(.singletons _ordsources39_h54),1,_ordsources39_h55,_ordsources39_h55⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources39_h56,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources39_h51 _ordsources39_h52)
theorem ordSrc393_ok : ordSrc393.check ordTable = true := ordCheck_of_fast ordSrc393 (by decide +kernel)

end MartonPFR.CertInner
