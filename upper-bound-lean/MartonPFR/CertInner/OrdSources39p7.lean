module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources46p9

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc397 : OrdinarySource := .rule 121 0 (.cyclic ⟨(.column 418 0 false ⟨121,_ordsources39_h73,_ordsources39_h74,_ordsources39_h75,_ordsources39_h75,_ordsources39_h76,_ordsources39_h76⟩),(.split ⟨#[1],_ordsources39_h73,_ordsources39_h77,#[[119]],_ordsources39_h76,_ordsources39_h78,_ordsources39_h79⟩ 1 (.singleton 0) (.column 418 0 false ⟨121,_ordsources39_h73,_ordsources39_h74,_ordsources39_h75,_ordsources39_h75,_ordsources39_h76,_ordsources39_h76⟩)),1,_ordsources39_h80,_ordsources39_h80⟩ ⟨(.column 418 0 false ⟨121,_ordsources39_h73,_ordsources39_h74,_ordsources39_h75,_ordsources39_h75,_ordsources39_h76,_ordsources39_h76⟩),(.column 405 0 false ⟨121,_ordsources39_h81,_ordsources39_h82,_ordsources39_h81,_ordsources39_h81,_ordsources39_h80,_ordsources39_h80⟩),1329227995784915872903807060280344577,_ordsources39_h83,_ordsources39_h84⟩ ⟨(.column 418 0 false ⟨121,_ordsources39_h73,_ordsources39_h74,_ordsources39_h75,_ordsources39_h75,_ordsources39_h76,_ordsources39_h76⟩),(.singletons _ordsources39_h85),1329227995784915872903807060280344576,_ordsources39_h83,_ordsources39_h84⟩ ⟨(.singletons _ordsources39_h85),(.singletons _ordsources39_h86),1,_ordsources39_h87,_ordsources39_h87⟩ (.trim ⟨(.singletons _ordsources39_h85),(.singletons _ordsources39_h86),1,_ordsources39_h87,_ordsources39_h87⟩ ⟨.empty,(.singleton 0),1,#[[0]],#[[0]]⟩ ⟨_ordsources39_h88,#[],1,0,#[],[]⟩ (.singleton 0)) _ordsources39_h83 _ordsources39_h84)
theorem ordSrc397_ok : ordSrc397.check ordTable = true := ordCheck_of_fast ordSrc397 (by decide +kernel)

end MartonPFR.CertInner
