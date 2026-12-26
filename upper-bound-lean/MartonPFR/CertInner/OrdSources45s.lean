module

public import MartonPFR.CertInner.Table

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources38p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc451 : OrdinarySource := .rule 29 0 (.add (.revcond ⟨#[],#[],1,0,#[],[]⟩ (.singleton 0) (.singleton 0) ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩) (.cond ⟨#[536870911],#[],1,0,#[],[]⟩ (.column 558 0 false ⟨⟨29,#[536870911],#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0],#[536870911],#[536870911],#[[0]],#[[0]]⟩,1,268435456,268435455,[0],[0]⟩) (.singleton 0)))
theorem ordSrc451_ok : ordSrc451.check ordTable = true := ordCheck_of_fast ordSrc451 (by decide +kernel)
def ordSrc455 : OrdinarySource := .rule 30 0 (.sub ⟨#[1006632959,67108864],#[1073741822,1],#[1073741823],#[1006632958,67108864,1],#[[0,1]],#[[0,1]],#[[1],[1],[0,1]],#[[0],[],[0]]⟩ (.split ⟨#[67108864],#[1006632959],#[1006632959,67108864],#[[1]],#[[0]],#[[],[0]],#[[0],[]]⟩ 67108864 (.singleton 26) (.column 559 0 false ⟨30,#[1006632959],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,28,29],#[536870911],#[536870911],#[[0]],#[[0]]⟩)) (.split ⟨#[1],#[1073741822],#[1073741822,1],#[[1]],#[[0]],#[[],[0]],#[[0],[]]⟩ 1 (.singleton 0) (.column 559 0 false ⟨30,#[1073741822],#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],#[536870911],#[536870911],#[[0]],#[[0]]⟩)) (.column 509 0 false ⟨30,#[1073741823],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],#[1073741823],#[1073741823],#[[0]],#[[0]]⟩) (.split ⟨#[67108864,1],#[1006632958],#[1006632958,67108864,1],#[[1],[2]],#[[0]],#[[],[0],[1]],#[[0],[],[]]⟩ 67108865 (.singletons #[26,0]) (.column 522 0 false ⟨30,#[1006632958],#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,28,29],#[268435455],#[268435455],#[[0]],#[[0]]⟩)))
theorem ordSrc455_ok : ordSrc455.check ordTable = true := ordCheck_of_fast ordSrc455 (by decide +kernel)
def ordSrc459 : OrdinarySource := .rule 30 0 (.add (.revcond ⟨#[],#[],1,0,#[],[]⟩ (.singleton 0) (.singleton 0) ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩) (.cond ⟨#[1073741823],#[],1,0,#[],[]⟩ (.column 562 0 false ⟨⟨30,#[1073741823],#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0],#[1073741823],#[1073741823],#[[0]],#[[0]]⟩,1,536870912,536870911,[0],[0]⟩) (.singleton 0)))
theorem ordSrc459_ok : ordSrc459.check ordTable = true := ordCheck_of_fast ordSrc459 (by decide +kernel)

end MartonPFR.CertInner
