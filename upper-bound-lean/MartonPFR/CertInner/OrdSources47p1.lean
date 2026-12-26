module

public import MartonPFR.CertInner.OrdSources47Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources102

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc471 : OrdinarySource := .rule 249 0 (.cyclic ⟨(.column 552 0 false ⟨249,_ordsources47_h17,_ordsources47_h18,_ordsources47_h19,_ordsources47_h19,_ordsources47_h20,_ordsources47_h20⟩),(.split ⟨#[1],_ordsources47_h17,_ordsources47_h21,#[[247]],_ordsources47_h20,_ordsources47_h22,_ordsources47_h23⟩ 1 (.singleton 0) (.column 552 0 false ⟨249,_ordsources47_h17,_ordsources47_h18,_ordsources47_h19,_ordsources47_h19,_ordsources47_h20,_ordsources47_h20⟩)),1,_ordsources47_h24,_ordsources47_h24⟩ ⟨(.column 552 0 false ⟨249,_ordsources47_h17,_ordsources47_h18,_ordsources47_h19,_ordsources47_h19,_ordsources47_h20,_ordsources47_h20⟩),(.column 549 0 false ⟨249,_ordsources47_h25,_ordsources47_h26,_ordsources47_h25,_ordsources47_h25,_ordsources47_h24,_ordsources47_h24⟩),452312848583266388373324160190187140051835877600158453279131187530910662657,_ordsources47_h27,_ordsources47_h28⟩ ⟨(.column 552 0 false ⟨249,_ordsources47_h17,_ordsources47_h18,_ordsources47_h19,_ordsources47_h19,_ordsources47_h20,_ordsources47_h20⟩),(.singletons _ordsources47_h29),452312848583266388373324160190187140051835877600158453279131187530910662656,_ordsources47_h27,_ordsources47_h28⟩ ⟨(.singletons _ordsources47_h29),(.singletons _ordsources47_h30),1,_ordsources47_h31,_ordsources47_h31⟩ (.trim ⟨(.singletons _ordsources47_h29),(.singletons _ordsources47_h30),1,_ordsources47_h31,_ordsources47_h31⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources47_h32,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources47_h27 _ordsources47_h28)
theorem ordSrc471_ok : ordSrc471.check ordTable = true := ordCheck_of_fast ordSrc471 (by decide +kernel)

end MartonPFR.CertInner
