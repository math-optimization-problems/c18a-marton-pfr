module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources40p9

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc399 : OrdinarySource := .rule 113 0 (.cyclic ⟨(.column 430 0 false ⟨113,_ordsources39_h105,_ordsources39_h106,_ordsources39_h107,_ordsources39_h107,_ordsources39_h108,_ordsources39_h108⟩),(.split ⟨#[1],_ordsources39_h105,_ordsources39_h109,#[[111]],_ordsources39_h108,_ordsources39_h110,_ordsources39_h111⟩ 1 (.singleton 0) (.column 430 0 false ⟨113,_ordsources39_h105,_ordsources39_h106,_ordsources39_h107,_ordsources39_h107,_ordsources39_h108,_ordsources39_h108⟩)),1,_ordsources39_h112,_ordsources39_h112⟩ ⟨(.column 430 0 false ⟨113,_ordsources39_h105,_ordsources39_h106,_ordsources39_h107,_ordsources39_h107,_ordsources39_h108,_ordsources39_h108⟩),(.column 399 0 false ⟨113,_ordsources39_h113,_ordsources39_h114,_ordsources39_h113,_ordsources39_h113,_ordsources39_h112,_ordsources39_h112⟩),5192296858534827628530496329220097,_ordsources39_h115,_ordsources39_h116⟩ ⟨(.column 430 0 false ⟨113,_ordsources39_h105,_ordsources39_h106,_ordsources39_h107,_ordsources39_h107,_ordsources39_h108,_ordsources39_h108⟩),(.singletons _ordsources39_h117),5192296858534827628530496329220096,_ordsources39_h115,_ordsources39_h116⟩ ⟨(.singletons _ordsources39_h117),(.singletons _ordsources39_h118),1,_ordsources39_h119,_ordsources39_h119⟩ (.trim ⟨(.singletons _ordsources39_h117),(.singletons _ordsources39_h118),1,_ordsources39_h119,_ordsources39_h119⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources39_h120,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources39_h115 _ordsources39_h116)
theorem ordSrc399_ok : ordSrc399.check ordTable = true := ordCheck_of_fast ordSrc399 (by decide +kernel)

end MartonPFR.CertInner
