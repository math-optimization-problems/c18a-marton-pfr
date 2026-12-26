module

public import MartonPFR.CertInner.OrdSources39Data

import MartonPFR.CertInner.FastCheck
import MartonPFR.CertInner.OrdSources43p4

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate

def ordSrc398 : OrdinarySource := .rule 182 0 (.sub ⟨_ordsources39_h89,_ordsources39_h90,_ordsources39_h91,_ordsources39_h92,_ordsources39_h93,_ordsources39_h94,_ordsources39_h95,_ordsources39_h96⟩ (.column 492 0 false ⟨182,_ordsources39_h89,_ordsources39_h97,_ordsources39_h90,_ordsources39_h90,_ordsources39_h98,_ordsources39_h98⟩) (.column 492 0 false ⟨182,_ordsources39_h90,_ordsources39_h99,_ordsources39_h90,_ordsources39_h90,_ordsources39_h98,_ordsources39_h98⟩) (.column 493 0 false ⟨182,_ordsources39_h91,_ordsources39_h100,_ordsources39_h101,_ordsources39_h101,_ordsources39_h102,_ordsources39_h102⟩) (.column 494 0 false ⟨182,_ordsources39_h92,_ordsources39_h103,_ordsources39_h92,_ordsources39_h92,_ordsources39_h104,_ordsources39_h104⟩))
theorem ordSrc398_ok : ordSrc398.check ordTable = true := ordCheck_of_fast ordSrc398 (by decide +kernel)

end MartonPFR.CertInner
