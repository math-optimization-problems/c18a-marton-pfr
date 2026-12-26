module

public import MartonPFR.CertInner.OrdSources38Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources41p8

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc387 : OrdinarySource := .rule 81 0 (.cyclic ⟨(.column 341 0 false ⟨81,_ordsources38_h74,_ordsources38_h75,_ordsources38_h76,_ordsources38_h76,_ordsources38_h77,_ordsources38_h77⟩),(.split ⟨#[1],_ordsources38_h74,_ordsources38_h78,#[[79]],_ordsources38_h77,_ordsources38_h79,_ordsources38_h80⟩ 1 (.singleton 0) (.column 341 0 false ⟨81,_ordsources38_h74,_ordsources38_h75,_ordsources38_h76,_ordsources38_h76,_ordsources38_h77,_ordsources38_h77⟩)),1,_ordsources38_h81,_ordsources38_h81⟩ ⟨(.column 341 0 false ⟨81,_ordsources38_h74,_ordsources38_h75,_ordsources38_h76,_ordsources38_h76,_ordsources38_h77,_ordsources38_h77⟩),(.column 381 0 false ⟨81,_ordsources38_h82,_ordsources38_h83,_ordsources38_h82,_ordsources38_h82,_ordsources38_h81,_ordsources38_h81⟩),1208925819614629174706177,_ordsources38_h84,_ordsources38_h85⟩ ⟨(.column 341 0 false ⟨81,_ordsources38_h74,_ordsources38_h75,_ordsources38_h76,_ordsources38_h76,_ordsources38_h77,_ordsources38_h77⟩),(.singletons _ordsources38_h86),1208925819614629174706176,_ordsources38_h84,_ordsources38_h85⟩ ⟨(.singletons _ordsources38_h86),(.singletons _ordsources38_h87),1,_ordsources38_h88,_ordsources38_h88⟩ (.trim ⟨(.singletons _ordsources38_h86),(.singletons _ordsources38_h87),1,_ordsources38_h88,_ordsources38_h88⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources38_h89,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources38_h84 _ordsources38_h85)
theorem ordSrc387_ok : ordSrc387.check ordTable = true := ordCheck_of_fast ordSrc387 (by decide +kernel)

end MartonPFR.CertInner
