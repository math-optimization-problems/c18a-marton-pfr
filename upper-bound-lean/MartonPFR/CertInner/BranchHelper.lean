module

public import MartonPFR.CertInner.Table
public import MartonPFR.PureKLBootstrap
import MartonPFR.CertInner.OrdSources38Data

open Convexity
open scoped Classical

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

public inductive CompiledPN where
  | fixed (pos neg : List (Nat × Nat)) : CompiledPN
  | affine (p0 n0 pA nA pB nB pD nD : List (Nat × Nat)) : CompiledPN

@[expose] public def pnToRow (pos neg : List (Nat × Nat)) : SparseRow :=
  pos.map (fun p => (p.1, (p.2 : Int))) ++ neg.map (fun p => (p.1, -(p.2 : Int)))

@[expose] public def CompiledPN.eval (c : CompiledPN) (p : KLCurvePoint) : SparseRow :=
  match c with
  | .fixed pos neg => pnToRow pos neg
  | .affine p0 n0 pA nA pB nB pD nD =>
    pnToRow p0 n0 ++ scaledRow p.a (pnToRow pA nA) ++
    scaledRow p.b (pnToRow pB nB) ++ scaledRow p.den (pnToRow pD nD)

@[expose] public def listWf1024 : List (Nat × Nat) → Bool
  | [] => true
  | (k, _) :: ps => Nat.ble k 1023 && listWf1024 ps

@[expose] public def CompiledPN.wf : CompiledPN → Bool
  | .fixed pos neg => listWf1024 pos && listWf1024 neg
  | .affine p0 n0 pA nA pB nB pD nD =>
    listWf1024 p0 && listWf1024 n0 && listWf1024 pA && listWf1024 nA &&
    listWf1024 pB && listWf1024 nB && listWf1024 pD && listWf1024 nD

@[expose] public def witnessNoCyclic {E F V : Type} : AdmissibleRowWitness E F V → Bool
  | .cyclic .. => false
  | .add l r => witnessNoCyclic l && witnessNoCyclic r
  | _ => true

@[expose] public def ordNoCyclic : OrdinarySource → Bool
  | .rule _ _ w => witnessNoCyclic w
  | .inverse _ => true

@[expose] public def shNoCyclic : SharedSource → Bool
  | .rule _ w => witnessNoCyclic w
  | .drop .. => true
  | .cluster .. => true

private theorem witnessNoCyclic_terms {E F V : Type} (o : ObservationSyntax E F V)
    (w : AdmissibleRowWitness E F V) (h : witnessNoCyclic w = true) (p : KLCurvePoint) :
    w.terms o p = w.terms o ⟨0, 0, 0⟩ := by
  induction w with
  | cyclic => simp [witnessNoCyclic] at h
  | add l r ihl ihr =>
    simp only [witnessNoCyclic, Bool.and_eq_true] at h
    simp only [AdmissibleRowWitness.terms, ihl h.1, ihr h.2]
  | _ => rfl

private theorem witness_terms_affine {E F V : Type} (o : ObservationSyntax E F V)
    (w : AdmissibleRowWitness E F V) (p : KLCurvePoint) (x : Nat → ℝ) :
    sparseValue (w.terms o p) x =
      sparseValue (w.terms o ⟨0, 0, 0⟩) x +
      (p.a : ℝ) * (sparseValue (w.terms o ⟨1, 0, 0⟩) x - sparseValue (w.terms o ⟨0, 0, 0⟩) x) +
      (p.b : ℝ) * (sparseValue (w.terms o ⟨0, 1, 0⟩) x - sparseValue (w.terms o ⟨0, 0, 0⟩) x) +
      (p.den : ℝ) * (sparseValue (w.terms o ⟨0, 0, 1⟩) x - sparseValue (w.terms o ⟨0, 0, 0⟩) x) := by
  induction w with
  | cyclic a b c u fee fw bw =>
    simp only [AdmissibleRowWitness.terms, AdmissibleRowWitness.cyclicTerms,
      sparseValue_append, sparseValue_scale, Int.cast_natCast, Nat.cast_zero, Nat.cast_one]
    ring
  | add l r ihl ihr =>
    simp only [AdmissibleRowWitness.terms, sparseValue_append]
    linarith
  | _ =>
    simp only [AdmissibleRowWitness.terms]
    ring

private theorem ordinary_terms_affine (s : OrdinarySource) (p : KLCurvePoint)
    (diag gen : KLCap) (x : Nat → ℝ) :
    sparseValue (s.terms p diag gen) x =
      sparseValue (s.terms ⟨0, 0, 0⟩ diag gen) x +
      (p.a : ℝ) * (sparseValue (s.terms ⟨1, 0, 0⟩ diag gen) x - sparseValue (s.terms ⟨0, 0, 0⟩ diag gen) x) +
      (p.b : ℝ) * (sparseValue (s.terms ⟨0, 1, 0⟩ diag gen) x - sparseValue (s.terms ⟨0, 0, 0⟩ diag gen) x) +
      (p.den : ℝ) * (sparseValue (s.terms ⟨0, 0, 1⟩ diag gen) x - sparseValue (s.terms ⟨0, 0, 0⟩ diag gen) x) := by
  cases s with
  | rule n c w => exact witness_terms_affine (ordinarySyntax #[] n c) w p x
  | inverse w => simp only [OrdinarySource.terms]; ring

private theorem shared_terms_affine (s : SharedSource) (p : KLCurvePoint) (x : Nat → ℝ) :
    sparseValue (s.terms p) x =
      sparseValue (s.terms ⟨0, 0, 0⟩) x +
      (p.a : ℝ) * (sparseValue (s.terms ⟨1, 0, 0⟩) x - sparseValue (s.terms ⟨0, 0, 0⟩) x) +
      (p.b : ℝ) * (sparseValue (s.terms ⟨0, 1, 0⟩) x - sparseValue (s.terms ⟨0, 0, 0⟩) x) +
      (p.den : ℝ) * (sparseValue (s.terms ⟨0, 0, 1⟩) x - sparseValue (s.terms ⟨0, 0, 0⟩) x) := by
  cases s with
  | rule n w => exact witness_terms_affine (sharedSyntax #[] #[] n) w p x
  | drop _ _ _ => simp only [SharedSource.terms]; ring
  | cluster u _ _ _ => cases u <;> (simp only [SharedSource.terms]; ring)

private theorem compiled_eval_affine (c : CompiledPN) (p : KLCurvePoint) (x : Nat → ℝ) :
    sparseValue (c.eval p) x =
      sparseValue (c.eval ⟨0, 0, 0⟩) x +
      (p.a : ℝ) * (sparseValue (c.eval ⟨1, 0, 0⟩) x - sparseValue (c.eval ⟨0, 0, 0⟩) x) +
      (p.b : ℝ) * (sparseValue (c.eval ⟨0, 1, 0⟩) x - sparseValue (c.eval ⟨0, 0, 0⟩) x) +
      (p.den : ℝ) * (sparseValue (c.eval ⟨0, 0, 1⟩) x - sparseValue (c.eval ⟨0, 0, 0⟩) x) := by
  cases c with
  | fixed pos neg => simp only [CompiledPN.eval]; ring
  | affine p0 n0 pA nA pB nB pD nD =>
    simp only [CompiledPN.eval, sparseValue_append, sparseValue_scale,
      Int.cast_natCast, Nat.cast_zero, Nat.cast_one]
    ring

public inductive Accum4 where
  | empty : Accum4
  | leaf (p n : Nat) : Accum4
  | node4 (a b c d : Accum4) : Accum4

@[expose] public def addLeafPos (v : Nat) : Accum4 → Accum4
  | .leaf p n => .leaf (Nat.add p v) n
  | _ => .leaf v 0

@[expose] public def addLeafNeg (v : Nat) : Accum4 → Accum4
  | .leaf p n => .leaf p (Nat.add n v)
  | _ => .leaf 0 v

@[expose] public def addPosL1 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match k with
    | 0 => .node4 (addLeafPos v a) b c e
    | 1 => .node4 a (addLeafPos v b) c e
    | 2 => .node4 a b (addLeafPos v c) e
    | _ => .node4 a b c (addLeafPos v e)
  | _ =>
    match k with
    | 0 => .node4 (.leaf v 0) .empty .empty .empty
    | 1 => .node4 .empty (.leaf v 0) .empty .empty
    | 2 => .node4 .empty .empty (.leaf v 0) .empty
    | _ => .node4 .empty .empty .empty (.leaf v 0)

@[expose] public def addPosL2 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL1 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addPosL1 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addPosL1 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addPosL1 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL1 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addPosL1 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addPosL1 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addPosL1 (Nat.div k 4) v .empty)

@[expose] public def addPosL3 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL2 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addPosL2 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addPosL2 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addPosL2 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL2 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addPosL2 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addPosL2 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addPosL2 (Nat.div k 4) v .empty)

@[expose] public def addPosL4 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL3 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addPosL3 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addPosL3 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addPosL3 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL3 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addPosL3 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addPosL3 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addPosL3 (Nat.div k 4) v .empty)

@[expose] public def addPosL5 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL4 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addPosL4 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addPosL4 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addPosL4 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addPosL4 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addPosL4 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addPosL4 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addPosL4 (Nat.div k 4) v .empty)

@[expose] public def addNegL1 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match k with
    | 0 => .node4 (addLeafNeg v a) b c e
    | 1 => .node4 a (addLeafNeg v b) c e
    | 2 => .node4 a b (addLeafNeg v c) e
    | _ => .node4 a b c (addLeafNeg v e)
  | _ =>
    match k with
    | 0 => .node4 (.leaf 0 v) .empty .empty .empty
    | 1 => .node4 .empty (.leaf 0 v) .empty .empty
    | 2 => .node4 .empty .empty (.leaf 0 v) .empty
    | _ => .node4 .empty .empty .empty (.leaf 0 v)

@[expose] public def addNegL2 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL1 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addNegL1 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addNegL1 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addNegL1 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL1 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addNegL1 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addNegL1 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addNegL1 (Nat.div k 4) v .empty)

@[expose] public def addNegL3 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL2 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addNegL2 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addNegL2 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addNegL2 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL2 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addNegL2 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addNegL2 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addNegL2 (Nat.div k 4) v .empty)

@[expose] public def addNegL4 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL3 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addNegL3 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addNegL3 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addNegL3 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL3 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addNegL3 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addNegL3 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addNegL3 (Nat.div k 4) v .empty)

@[expose] public def addNegL5 (k v : Nat) : Accum4 → Accum4
  | .node4 a b c e =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL4 (Nat.div k 4) v a) b c e
    | 1 => .node4 a (addNegL4 (Nat.div k 4) v b) c e
    | 2 => .node4 a b (addNegL4 (Nat.div k 4) v c) e
    | _ => .node4 a b c (addNegL4 (Nat.div k 4) v e)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (addNegL4 (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (addNegL4 (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (addNegL4 (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (addNegL4 (Nat.div k 4) v .empty)

@[expose] public def addPosList (w : Nat) : List (Nat × Nat) → Accum4 → Accum4
  | [], t => t
  | (idx, 1) :: ps, t => addPosList w ps (addPosL5 idx w t)
  | (idx, c) :: ps, t => addPosList w ps (addPosL5 idx (Nat.mul w c) t)

@[expose] public def addNegList (w : Nat) : List (Nat × Nat) → Accum4 → Accum4
  | [], t => t
  | (idx, 1) :: ps, t => addNegList w ps (addNegL5 idx w t)
  | (idx, c) :: ps, t => addNegList w ps (addNegL5 idx (Nat.mul w c) t)

@[expose] public def addPN (w : Nat) (p : KLCurvePoint) (c : CompiledPN) (t : Accum4) : Accum4 :=
  match c with
  | .fixed pos neg => addNegList w neg (addPosList w pos t)
  | .affine p0 n0 pA nA pB nB pD nD =>
    let t1 := addNegList w n0 (addPosList w p0 t)
    let wA := Nat.mul w p.a
    let t2 := addNegList wA nA (addPosList wA pA t1)
    let wB := Nat.mul w p.b
    let t3 := addNegList wB nB (addPosList wB pB t2)
    let wD := Nat.mul w p.den
    addNegList wD nD (addPosList wD pD t3)

@[expose] public def strictLeaf4 (p n : Nat) : Accum4 :=
  match Nat.sub p n, Nat.sub n p with
  | 0, 0 => .empty
  | d + 1, 0 => .leaf (Nat.add d 1) 0
  | 0, d + 1 => .leaf 0 (Nat.add d 1)
  | _, _ => .leaf p n

@[expose] public def strictNode4 (a b c e : Accum4) : Accum4 :=
  match a, b, c, e with
  | .empty, .empty, .empty, .empty => .empty
  | a', b', c', e' => .node4 a' b' c' e'

@[expose] public def prune4 : Accum4 → Accum4
  | .empty => .empty
  | .leaf p n => strictLeaf4 p n
  | .node4 a b c e => strictNode4 (prune4 a) (prune4 b) (prune4 c) (prune4 e)

@[expose] public def allZero4 : Accum4 → Bool
  | .empty => true
  | .leaf p n => Nat.beq p n
  | .node4 a b c e =>
    match allZero4 a with
    | false => false
    | true => match allZero4 b with
      | false => false
      | true => match allZero4 c with
        | false => false
        | true => allZero4 e

@[expose] public def stepV3B (ordGet shGet : Nat → Option CompiledPN) (cGet : Nat → Option KLCurvePoint) :
    Accum4 → List (Nat × Bool × Nat × Nat) → Option Accum4
  | acc, [] => some acc
  | acc, (w, isSh, srcIdx, curveIdx) :: rest =>
    match cGet curveIdx with
    | none => none
    | some p =>
      match (if isSh then shGet srcIdx else ordGet srcIdx) with
      | none => none
      | some c => stepV3B ordGet shGet cGet (addPN w p c acc) rest

@[expose] public def goV3B (ordGet shGet : Nat → Option CompiledPN) (cGet : Nat → Option KLCurvePoint) :
    Accum4 → List (List (Nat × Bool × Nat × Nat)) → Bool
  | acc, [] => allZero4 acc
  | acc, chunk :: rest =>
    match stepV3B ordGet shGet cGet acc chunk with
    | none => false
    | some t1 =>
      match prune4 t1 with
      | .empty => goV3B ordGet shGet cGet .empty rest
      | .leaf p n => goV3B ordGet shGet cGet (.leaf p n) rest
      | .node4 a b c e => goV3B ordGet shGet cGet (.node4 a b c e) rest

@[expose] public def checkV3B (ordGet shGet : Nat → Option CompiledPN) (cGet : Nat → Option KLCurvePoint)
    (dVal axVal bsVal w0 : Nat) (chunks : List (List (Nat × Bool × Nat × Nat))) : Bool :=
  let t0 := addNegL5 2 (Nat.mul w0 bsVal) (addNegL5 1 (Nat.mul w0 axVal) (addPosL5 0 (Nat.mul w0 dVal) .empty))
  goV3B ordGet shGet cGet t0 chunks

private def wf4 : Nat → Accum4 → Prop
  | _, .empty => True
  | 0, .leaf _ _ => True
  | _ + 1, .leaf _ _ => False
  | 0, .node4 _ _ _ _ => False
  | d + 1, .node4 a b c e => wf4 d a ∧ wf4 d b ∧ wf4 d c ∧ wf4 d e

private noncomputable def eval4 (x : Nat → ℝ) : Nat → Nat → Nat → Accum4 → ℝ
  | _, _, _, .empty => 0
  | 0, b, _, .leaf p n => ((p : ℝ) - (n : ℝ)) * x b
  | _ + 1, _, _, .leaf _ _ => 0
  | 0, _, _, .node4 _ _ _ _ => 0
  | d + 1, b, s, .node4 a0 a1 a2 a3 =>
    eval4 x d b (4 * s) a0 +
    eval4 x d (b + s) (4 * s) a1 +
    eval4 x d (b + 2 * s) (4 * s) a2 +
    eval4 x d (b + 3 * s) (4 * s) a3

private theorem addLeafPos_eval (x : Nat → ℝ) (b s v : Nat) (t : Accum4) (hw : wf4 0 t) :
    wf4 0 (addLeafPos v t) ∧ eval4 x 0 b (4 * s) (addLeafPos v t) = eval4 x 0 b (4 * s) t + (v : ℝ) * x b := by
  cases t with
  | empty => exact ⟨trivial, by simp [addLeafPos, eval4]⟩
  | leaf p n => exact ⟨trivial, by simp only [addLeafPos, eval4, Nat.add_eq, Nat.cast_add]; ring⟩
  | node4 _ _ _ _ => exact False.elim hw

private theorem addLeafNeg_eval (x : Nat → ℝ) (b s v : Nat) (t : Accum4) (hw : wf4 0 t) :
    wf4 0 (addLeafNeg v t) ∧ eval4 x 0 b (4 * s) (addLeafNeg v t) = eval4 x 0 b (4 * s) t - (v : ℝ) * x b := by
  cases t with
  | empty => exact ⟨trivial, by simp only [addLeafNeg, eval4, Nat.cast_zero, zero_sub]; ring⟩
  | leaf p n => exact ⟨trivial, by simp only [addLeafNeg, eval4, Nat.add_eq, Nat.cast_add]; ring⟩
  | node4 _ _ _ _ => exact False.elim hw

private theorem addPosL1_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4)
    (hk : k < 4) (hw : wf4 1 t) :
    wf4 1 (addPosL1 k v t) ∧ eval4 x 1 b s (addPosL1 k v t) = eval4 x 1 b s t + (v : ℝ) * x (b + k * s) := by
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases t with
  | leaf _ _ => exact False.elim hw
  | empty =>
    rcases hk4 with rfl | rfl | rfl | rfl <;>
      exact ⟨⟨trivial, trivial, trivial, trivial⟩, by simp [addPosL1, eval4]⟩
  | node4 a0 a1 a2 a3 =>
    obtain ⟨h0, h1, h2, h3⟩ := hw
    rcases hk4 with rfl | rfl | rfl | rfl
    · obtain ⟨hw', he'⟩ := addLeafPos_eval x b s v a0 h0
      exact ⟨⟨hw', h1, h2, h3⟩, by simp only [addPosL1, eval4, Nat.zero_mul, Nat.add_zero]; linarith⟩
    · obtain ⟨hw', he'⟩ := addLeafPos_eval x (b + s) s v a1 h1
      exact ⟨⟨h0, hw', h2, h3⟩, by simp only [addPosL1, eval4, Nat.one_mul]; linarith⟩
    · obtain ⟨hw', he'⟩ := addLeafPos_eval x (b + 2 * s) s v a2 h2
      exact ⟨⟨h0, h1, hw', h3⟩, by simp only [addPosL1, eval4]; linarith⟩
    · obtain ⟨hw', he'⟩ := addLeafPos_eval x (b + 3 * s) s v a3 h3
      exact ⟨⟨h0, h1, h2, hw'⟩, by simp only [addPosL1, eval4]; linarith⟩

private theorem addNegL1_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4)
    (hk : k < 4) (hw : wf4 1 t) :
    wf4 1 (addNegL1 k v t) ∧ eval4 x 1 b s (addNegL1 k v t) = eval4 x 1 b s t - (v : ℝ) * x (b + k * s) := by
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases t with
  | leaf _ _ => exact False.elim hw
  | empty =>
    rcases hk4 with rfl | rfl | rfl | rfl <;>
      exact ⟨⟨trivial, trivial, trivial, trivial⟩, by simp [addNegL1, eval4]⟩
  | node4 a0 a1 a2 a3 =>
    obtain ⟨h0, h1, h2, h3⟩ := hw
    rcases hk4 with rfl | rfl | rfl | rfl
    · obtain ⟨hw', he'⟩ := addLeafNeg_eval x b s v a0 h0
      exact ⟨⟨hw', h1, h2, h3⟩, by simp only [addNegL1, eval4, Nat.zero_mul, Nat.add_zero]; linarith⟩
    · obtain ⟨hw', he'⟩ := addLeafNeg_eval x (b + s) s v a1 h1
      exact ⟨⟨h0, hw', h2, h3⟩, by simp only [addNegL1, eval4, Nat.one_mul]; linarith⟩
    · obtain ⟨hw', he'⟩ := addLeafNeg_eval x (b + 2 * s) s v a2 h2
      exact ⟨⟨h0, h1, hw', h3⟩, by simp only [addNegL1, eval4]; linarith⟩
    · obtain ⟨hw', he'⟩ := addLeafNeg_eval x (b + 3 * s) s v a3 h3
      exact ⟨⟨h0, h1, h2, hw'⟩, by simp only [addNegL1, eval4]; linarith⟩

private theorem wf4_empty (d : Nat) : wf4 d .empty := by
  cases d <;> trivial

private theorem idx_mod4 (b s k r : Nat) (hr : Nat.mod k 4 = r) :
    b + r * s + Nat.div k 4 * (4 * s) = b + k * s := by
  have hdm : 4 * Nat.div k 4 + r = k := by rw [← hr]; exact Nat.div_add_mod k 4
  calc b + r * s + Nat.div k 4 * (4 * s)
      = b + (4 * Nat.div k 4 + r) * s := by ring
    _ = b + k * s := by rw [hdm]

private def step4Aux (f : Nat → Nat → Accum4 → Accum4) (k v : Nat) : Accum4 → Accum4
  | .node4 a0 a1 a2 a3 =>
    match Nat.mod k 4 with
    | 0 => .node4 (f (Nat.div k 4) v a0) a1 a2 a3
    | 1 => .node4 a0 (f (Nat.div k 4) v a1) a2 a3
    | 2 => .node4 a0 a1 (f (Nat.div k 4) v a2) a3
    | _ => .node4 a0 a1 a2 (f (Nat.div k 4) v a3)
  | _ =>
    match Nat.mod k 4 with
    | 0 => .node4 (f (Nat.div k 4) v .empty) .empty .empty .empty
    | 1 => .node4 .empty (f (Nat.div k 4) v .empty) .empty .empty
    | 2 => .node4 .empty .empty (f (Nat.div k 4) v .empty) .empty
    | _ => .node4 .empty .empty .empty (f (Nat.div k 4) v .empty)

private theorem addStep4_sound (x : Nat → ℝ) (d : Nat)
    (f : Nat → Nat → Accum4 → Accum4) (δ : Nat → ℝ)
    (hf : ∀ b s k v t, k < 4 ^ d → wf4 d t →
      wf4 d (f k v t) ∧ eval4 x d b s (f k v t) = eval4 x d b s t + δ v * x (b + k * s))
    (b s k v : Nat) (t : Accum4) (hk : k < 4 ^ (d + 1)) (hw : wf4 (d + 1) t) :
    wf4 (d + 1) (step4Aux f k v t) ∧
    eval4 x (d + 1) b s (step4Aux f k v t) = eval4 x (d + 1) b s t + δ v * x (b + k * s) := by
  have hq : Nat.div k 4 < 4 ^ d := by
    have hpow : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ 4 d
    have : k < 4 ^ d * 4 := hpow ▸ hk
    exact Nat.div_lt_of_lt_mul (by omega)
  have hmod : Nat.mod k 4 = 0 ∨ Nat.mod k 4 = 1 ∨ Nat.mod k 4 = 2 ∨ Nat.mod k 4 = 3 := by
    change k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3
    omega
  cases t with
  | leaf _ _ => exact False.elim hw
  | empty =>
    rcases hmod with hm | hm | hm | hm
    · obtain ⟨hw', he'⟩ := hf b (4 * s) (Nat.div k 4) v .empty hq (wf4_empty d)
      have hi := idx_mod4 b s k 0 hm
      simp only [Nat.zero_mul, Nat.add_zero] at hi
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨hw', trivial, trivial, trivial⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring
    · obtain ⟨hw', he'⟩ := hf (b + s) (4 * s) (Nat.div k 4) v .empty hq (wf4_empty d)
      have hi := idx_mod4 b s k 1 hm
      simp only [Nat.one_mul] at hi
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨trivial, hw', trivial, trivial⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring
    · obtain ⟨hw', he'⟩ := hf (b + 2 * s) (4 * s) (Nat.div k 4) v .empty hq (wf4_empty d)
      have hi := idx_mod4 b s k 2 hm
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨trivial, trivial, hw', trivial⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring
    · obtain ⟨hw', he'⟩ := hf (b + 3 * s) (4 * s) (Nat.div k 4) v .empty hq (wf4_empty d)
      have hi := idx_mod4 b s k 3 hm
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨trivial, trivial, trivial, hw'⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring
  | node4 a0 a1 a2 a3 =>
    obtain ⟨h0, h1, h2, h3⟩ := hw
    rcases hmod with hm | hm | hm | hm
    · obtain ⟨hw', he'⟩ := hf b (4 * s) (Nat.div k 4) v a0 hq h0
      have hi := idx_mod4 b s k 0 hm
      simp only [Nat.zero_mul, Nat.add_zero] at hi
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨hw', h1, h2, h3⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring
    · obtain ⟨hw', he'⟩ := hf (b + s) (4 * s) (Nat.div k 4) v a1 hq h1
      have hi := idx_mod4 b s k 1 hm
      simp only [Nat.one_mul] at hi
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨h0, hw', h2, h3⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring
    · obtain ⟨hw', he'⟩ := hf (b + 2 * s) (4 * s) (Nat.div k 4) v a2 hq h2
      have hi := idx_mod4 b s k 2 hm
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨h0, h1, hw', h3⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring
    · obtain ⟨hw', he'⟩ := hf (b + 3 * s) (4 * s) (Nat.div k 4) v a3 hq h3
      have hi := idx_mod4 b s k 3 hm
      refine ⟨by simp only [step4Aux, hm, wf4]; exact ⟨h0, h1, h2, hw'⟩, ?_⟩
      simp only [step4Aux, hm, eval4, he', hi]; ring

private theorem addPosL2_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4) (hk : k < 4 ^ 2) (hw : wf4 2 t) :
    wf4 2 (addPosL2 k v t) ∧ eval4 x 2 b s (addPosL2 k v t) = eval4 x 2 b s t + (v : ℝ) * x (b + k * s) := by
  have heq : addPosL2 k v t = step4Aux addPosL1 k v t := by cases t <;> rfl
  rw [heq]
  exact addStep4_sound x 1 addPosL1 (fun v => (v : ℝ)) (fun b s k v t hk hw => addPosL1_sound x b s k v t hk hw) b s k v t hk hw

private theorem addPosL3_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4) (hk : k < 4 ^ 3) (hw : wf4 3 t) :
    wf4 3 (addPosL3 k v t) ∧ eval4 x 3 b s (addPosL3 k v t) = eval4 x 3 b s t + (v : ℝ) * x (b + k * s) := by
  have heq : addPosL3 k v t = step4Aux addPosL2 k v t := by cases t <;> rfl
  rw [heq]
  exact addStep4_sound x 2 addPosL2 (fun v => (v : ℝ)) (fun b s k v t hk hw => addPosL2_sound x b s k v t hk hw) b s k v t hk hw

private theorem addPosL4_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4) (hk : k < 4 ^ 4) (hw : wf4 4 t) :
    wf4 4 (addPosL4 k v t) ∧ eval4 x 4 b s (addPosL4 k v t) = eval4 x 4 b s t + (v : ℝ) * x (b + k * s) := by
  have heq : addPosL4 k v t = step4Aux addPosL3 k v t := by cases t <;> rfl
  rw [heq]
  exact addStep4_sound x 3 addPosL3 (fun v => (v : ℝ)) (fun b s k v t hk hw => addPosL3_sound x b s k v t hk hw) b s k v t hk hw

private theorem addPosL5_sound (x : Nat → ℝ) (k v : Nat) (t : Accum4) (hk : k < 1024) (hw : wf4 5 t) :
    wf4 5 (addPosL5 k v t) ∧ eval4 x 5 0 1 (addPosL5 k v t) = eval4 x 5 0 1 t + (v : ℝ) * x k := by
  have heq : addPosL5 k v t = step4Aux addPosL4 k v t := by cases t <;> rfl
  rw [heq]
  have h := addStep4_sound x 4 addPosL4 (fun v => (v : ℝ)) (fun b s k v t hk hw => addPosL4_sound x b s k v t hk hw) 0 1 k v t hk hw
  simpa using h

private theorem addNegL2_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4) (hk : k < 4 ^ 2) (hw : wf4 2 t) :
    wf4 2 (addNegL2 k v t) ∧ eval4 x 2 b s (addNegL2 k v t) = eval4 x 2 b s t + (-(v : ℝ)) * x (b + k * s) := by
  have heq : addNegL2 k v t = step4Aux addNegL1 k v t := by cases t <;> rfl
  rw [heq]
  refine addStep4_sound x 1 addNegL1 (fun v => -(v : ℝ)) ?_ b s k v t hk hw
  intro b' s' k' v' t' hk' hw'
  obtain ⟨h1, h2⟩ := addNegL1_sound x b' s' k' v' t' hk' hw'
  exact ⟨h1, by linarith⟩

private theorem addNegL3_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4) (hk : k < 4 ^ 3) (hw : wf4 3 t) :
    wf4 3 (addNegL3 k v t) ∧ eval4 x 3 b s (addNegL3 k v t) = eval4 x 3 b s t + (-(v : ℝ)) * x (b + k * s) := by
  have heq : addNegL3 k v t = step4Aux addNegL2 k v t := by cases t <;> rfl
  rw [heq]
  exact addStep4_sound x 2 addNegL2 (fun v => -(v : ℝ)) (fun b s k v t hk hw => addNegL2_sound x b s k v t hk hw) b s k v t hk hw

private theorem addNegL4_sound (x : Nat → ℝ) (b s k v : Nat) (t : Accum4) (hk : k < 4 ^ 4) (hw : wf4 4 t) :
    wf4 4 (addNegL4 k v t) ∧ eval4 x 4 b s (addNegL4 k v t) = eval4 x 4 b s t + (-(v : ℝ)) * x (b + k * s) := by
  have heq : addNegL4 k v t = step4Aux addNegL3 k v t := by cases t <;> rfl
  rw [heq]
  exact addStep4_sound x 3 addNegL3 (fun v => -(v : ℝ)) (fun b s k v t hk hw => addNegL3_sound x b s k v t hk hw) b s k v t hk hw

private theorem addNegL5_sound (x : Nat → ℝ) (k v : Nat) (t : Accum4) (hk : k < 1024) (hw : wf4 5 t) :
    wf4 5 (addNegL5 k v t) ∧ eval4 x 5 0 1 (addNegL5 k v t) = eval4 x 5 0 1 t - (v : ℝ) * x k := by
  have heq : addNegL5 k v t = step4Aux addNegL4 k v t := by cases t <;> rfl
  rw [heq]
  obtain ⟨h1, h2⟩ := addStep4_sound x 4 addNegL4 (fun v => -(v : ℝ)) (fun b s k v t hk hw => addNegL4_sound x b s k v t hk hw) 0 1 k v t hk hw
  exact ⟨h1, by simp only [Nat.mul_one, Nat.zero_add] at h2; linarith⟩

private theorem addPosList_sound (x : Nat → ℝ) (w : Nat) (ps : List (Nat × Nat)) (t : Accum4)
    (hp : listWf1024 ps = true) (hw : wf4 5 t) :
    wf4 5 (addPosList w ps t) ∧
    eval4 x 5 0 1 (addPosList w ps t) = eval4 x 5 0 1 t + (w : ℝ) * sparseValue (ps.map fun p => (p.1, (p.2 : Int))) x := by
  induction ps generalizing t with
  | nil => exact ⟨hw, by simp [addPosList, sparseValue]⟩
  | cons p ps ih =>
    rcases p with ⟨idx, c⟩
    simp only [listWf1024, Bool.and_eq_true] at hp
    have hidx : idx < 1024 := by have := Nat.le_of_ble_eq_true hp.1; omega
    by_cases hc : c = 1
    · subst hc
      obtain ⟨hw1, he1⟩ := addPosL5_sound x idx w t hidx hw
      obtain ⟨hw2, he2⟩ := ih (addPosL5 idx w t) hp.2 hw1
      refine ⟨hw2, ?_⟩
      simp only [addPosList, he2, he1, List.map_cons, sparseValue, List.sum_cons, Nat.cast_one]
      ring
    · have hstep : addPosList w ((idx, c) :: ps) t = addPosList w ps (addPosL5 idx (Nat.mul w c) t) := by
        cases c with
        | zero => rfl
        | succ c' => cases c' with | zero => exact absurd rfl hc | succ _ => rfl
      rw [hstep]
      obtain ⟨hw1, he1⟩ := addPosL5_sound x idx (Nat.mul w c) t hidx hw
      obtain ⟨hw2, he2⟩ := ih (addPosL5 idx (Nat.mul w c) t) hp.2 hw1
      refine ⟨hw2, ?_⟩
      rw [he2, he1]
      simp only [List.map_cons, sparseValue, List.sum_cons, Int.cast_natCast, Nat.mul_eq, Nat.cast_mul]
      ring

private theorem addNegList_sound (x : Nat → ℝ) (w : Nat) (ps : List (Nat × Nat)) (t : Accum4)
    (hp : listWf1024 ps = true) (hw : wf4 5 t) :
    wf4 5 (addNegList w ps t) ∧
    eval4 x 5 0 1 (addNegList w ps t) = eval4 x 5 0 1 t + (w : ℝ) * sparseValue (ps.map fun p => (p.1, -(p.2 : Int))) x := by
  induction ps generalizing t with
  | nil => exact ⟨hw, by simp [addNegList, sparseValue]⟩
  | cons p ps ih =>
    rcases p with ⟨idx, c⟩
    simp only [listWf1024, Bool.and_eq_true] at hp
    have hidx : idx < 1024 := by have := Nat.le_of_ble_eq_true hp.1; omega
    by_cases hc : c = 1
    · subst hc
      obtain ⟨hw1, he1⟩ := addNegL5_sound x idx w t hidx hw
      obtain ⟨hw2, he2⟩ := ih (addNegL5 idx w t) hp.2 hw1
      refine ⟨hw2, ?_⟩
      simp only [addNegList, he2, he1, List.map_cons, sparseValue, List.sum_cons, Int.cast_neg, Nat.cast_one]
      ring
    · have hstep : addNegList w ((idx, c) :: ps) t = addNegList w ps (addNegL5 idx (Nat.mul w c) t) := by
        cases c with
        | zero => rfl
        | succ c' => cases c' with | zero => exact absurd rfl hc | succ _ => rfl
      rw [hstep]
      obtain ⟨hw1, he1⟩ := addNegL5_sound x idx (Nat.mul w c) t hidx hw
      obtain ⟨hw2, he2⟩ := ih (addNegL5 idx (Nat.mul w c) t) hp.2 hw1
      refine ⟨hw2, ?_⟩
      rw [he2, he1]
      simp only [List.map_cons, sparseValue, List.sum_cons, Int.cast_neg, Int.cast_natCast, Nat.mul_eq, Nat.cast_mul]
      ring

private theorem addPN_sound (x : Nat → ℝ) (w : Nat) (p : KLCurvePoint) (c : CompiledPN) (t : Accum4)
    (hc : c.wf = true) (hw : wf4 5 t) :
    wf4 5 (addPN w p c t) ∧
    eval4 x 5 0 1 (addPN w p c t) = eval4 x 5 0 1 t + (w : ℝ) * sparseValue (c.eval p) x := by
  cases c with
  | fixed pos neg =>
    simp only [CompiledPN.wf, Bool.and_eq_true] at hc
    obtain ⟨hw1, he1⟩ := addPosList_sound x w pos t hc.1 hw
    obtain ⟨hw2, he2⟩ := addNegList_sound x w neg _ hc.2 hw1
    refine ⟨hw2, ?_⟩
    simp only [addPN, CompiledPN.eval, pnToRow, sparseValue_append]
    linarith
  | affine p0 n0 pA nA pB nB pD nD =>
    simp only [CompiledPN.wf, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hp0, hn0⟩, hpA⟩, hnA⟩, hpB⟩, hnB⟩, hpD⟩, hnD⟩ := hc
    obtain ⟨w1, e1⟩ := addPosList_sound x w p0 t hp0 hw
    obtain ⟨w2, e2⟩ := addNegList_sound x w n0 _ hn0 w1
    obtain ⟨w3, e3⟩ := addPosList_sound x (Nat.mul w p.a) pA _ hpA w2
    obtain ⟨w4, e4⟩ := addNegList_sound x (Nat.mul w p.a) nA _ hnA w3
    obtain ⟨w5, e5⟩ := addPosList_sound x (Nat.mul w p.b) pB _ hpB w4
    obtain ⟨w6, e6⟩ := addNegList_sound x (Nat.mul w p.b) nB _ hnB w5
    obtain ⟨w7, e7⟩ := addPosList_sound x (Nat.mul w p.den) pD _ hpD w6
    obtain ⟨w8, e8⟩ := addNegList_sound x (Nat.mul w p.den) nD _ hnD w7
    refine ⟨w8, ?_⟩
    simp only [addPN, CompiledPN.eval, pnToRow, sparseValue_append, sparseValue_scale,
      Int.cast_natCast, Nat.mul_eq, Nat.cast_mul] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
    linarith

private theorem strictLeaf4_sound (x : Nat → ℝ) (b s p n : Nat) :
    wf4 0 (strictLeaf4 p n) ∧ eval4 x 0 b s (strictLeaf4 p n) = eval4 x 0 b s (.leaf p n) := by
  unfold strictLeaf4
  cases h1 : Nat.sub p n with
  | zero =>
    have h1' : p - n = 0 := h1
    cases h2 : Nat.sub n p with
    | zero =>
      have h2' : n - p = 0 := h2
      have heq : p = n := by omega
      subst heq
      exact ⟨trivial, by simp [eval4]⟩
    | succ d =>
      have h2' : n - p = d + 1 := h2
      have hle : p ≤ n := by omega
      have hsub : ((n - p : Nat) : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub hle
      refine ⟨trivial, ?_⟩
      simp only [eval4, Nat.cast_zero, zero_sub]
      rw [show ((Nat.add d 1 : Nat) : ℝ) = (n : ℝ) - (p : ℝ) by rw [← hsub]; exact_mod_cast h2'.symm]
      ring
  | succ d =>
    have h1' : p - n = d + 1 := h1
    cases h2 : Nat.sub n p with
    | zero =>
      have h2' : n - p = 0 := h2
      have hle : n ≤ p := by omega
      have hsub : ((p - n : Nat) : ℝ) = (p : ℝ) - (n : ℝ) := Nat.cast_sub hle
      refine ⟨trivial, ?_⟩
      simp only [eval4, Nat.cast_zero, sub_zero]
      rw [show ((Nat.add d 1 : Nat) : ℝ) = (p : ℝ) - (n : ℝ) by rw [← hsub]; exact_mod_cast h1'.symm]
    | succ _ => exact ⟨trivial, rfl⟩

private theorem strictNode4_sound (x : Nat → ℝ) (d b s : Nat) (a0 a1 a2 a3 : Accum4)
    (h0 : wf4 d a0) (h1 : wf4 d a1) (h2 : wf4 d a2) (h3 : wf4 d a3) :
    wf4 (d + 1) (strictNode4 a0 a1 a2 a3) ∧
    eval4 x (d + 1) b s (strictNode4 a0 a1 a2 a3) = eval4 x (d + 1) b s (.node4 a0 a1 a2 a3) := by
  unfold strictNode4
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    first | exact ⟨trivial, by simp [eval4]⟩ | exact ⟨⟨h0, h1, h2, h3⟩, rfl⟩

private theorem prune4_sound (x : Nat → ℝ) : ∀ (d b s : Nat) (t : Accum4),
    wf4 d t → wf4 d (prune4 t) ∧ eval4 x d b s (prune4 t) = eval4 x d b s t := by
  intro d
  induction d with
  | zero =>
    intro b s t hw
    cases t with
    | empty => exact ⟨trivial, rfl⟩
    | leaf p n => exact strictLeaf4_sound x b s p n
    | node4 _ _ _ _ => exact False.elim hw
  | succ d ih =>
    intro b s t hw
    cases t with
    | empty => exact ⟨trivial, rfl⟩
    | leaf _ _ => exact False.elim hw
    | node4 a0 a1 a2 a3 =>
      obtain ⟨w0, e0⟩ := ih b (4 * s) a0 hw.1
      obtain ⟨w1, e1⟩ := ih (b + s) (4 * s) a1 hw.2.1
      obtain ⟨w2, e2⟩ := ih (b + 2 * s) (4 * s) a2 hw.2.2.1
      obtain ⟨w3, e3⟩ := ih (b + 3 * s) (4 * s) a3 hw.2.2.2
      obtain ⟨wn, en⟩ := strictNode4_sound x d b s (prune4 a0) (prune4 a1) (prune4 a2) (prune4 a3) w0 w1 w2 w3
      refine ⟨wn, ?_⟩
      simp only [prune4, en, eval4, e0, e1, e2, e3]

private theorem allZero4_sound (x : Nat → ℝ) : ∀ (d b s : Nat) (t : Accum4),
    allZero4 t = true → eval4 x d b s t = 0 := by
  intro d
  induction d with
  | zero =>
    intro b s t hz
    cases t with
    | empty => rfl
    | leaf p n =>
      have heq : p = n := Nat.eq_of_beq_eq_true hz
      simp [eval4, heq]
    | node4 _ _ _ _ => rfl
  | succ d ih =>
    intro b s t hz
    cases t with
    | empty => rfl
    | leaf _ _ => rfl
    | node4 a0 a1 a2 a3 =>
      unfold allZero4 at hz
      cases h0 : allZero4 a0 <;> simp only [h0] at hz
      · cases hz
      cases h1 : allZero4 a1 <;> simp only [h1] at hz
      · cases hz
      cases h2 : allZero4 a2 <;> simp only [h2] at hz
      · cases hz
      simp only [eval4, ih _ _ _ h0, ih _ _ _ h1, ih _ _ _ h2, ih _ _ _ hz, add_zero]

@[expose] public def addSparsePos4 : SparseRow → Accum4 → Option Accum4
  | [], t => some t
  | (k, c) :: ps, t =>
    match Nat.ble k 1023 with
    | false => none
    | true =>
      let t1 := match c with
        | Int.ofNat n => addPosL5 k n t
        | Int.negSucc n => addNegL5 k (Nat.add n 1) t
      addSparsePos4 ps t1

@[expose] public def addSparseNeg4 : SparseRow → Accum4 → Option Accum4
  | [], t => some t
  | (k, c) :: ps, t =>
    match Nat.ble k 1023 with
    | false => none
    | true =>
      let t1 := match c with
        | Int.ofNat n => addNegL5 k n t
        | Int.negSucc n => addPosL5 k (Nat.add n 1) t
      addSparseNeg4 ps t1

@[expose] public def sameRow4 (a b : SparseRow) : Bool :=
  match addSparsePos4 a .empty with
  | none => false
  | some t1 =>
    match addSparseNeg4 b t1 with
    | none => false
    | some t2 => allZero4 t2

@[expose] public def checkCompiledOrd (c : CompiledPN) (s : OrdinarySource) (diag gen : KLCap) : Bool :=
  c.wf && match c with
  | .fixed pos neg =>
    ordNoCyclic s && sameRow4 (pnToRow pos neg) (s.terms ⟨0, 0, 0⟩ diag gen)
  | .affine .. =>
    sameRow4 (c.eval ⟨0, 0, 0⟩) (s.terms ⟨0, 0, 0⟩ diag gen) &&
    sameRow4 (c.eval ⟨1, 0, 0⟩) (s.terms ⟨1, 0, 0⟩ diag gen) &&
    sameRow4 (c.eval ⟨0, 1, 0⟩) (s.terms ⟨0, 1, 0⟩ diag gen) &&
    sameRow4 (c.eval ⟨0, 0, 1⟩) (s.terms ⟨0, 0, 1⟩ diag gen)

@[expose] public def checkCompiledSh (c : CompiledPN) (s : SharedSource) : Bool :=
  c.wf && match c with
  | .fixed pos neg =>
    shNoCyclic s && sameRow4 (pnToRow pos neg) (s.terms ⟨0, 0, 0⟩)
  | .affine .. =>
    sameRow4 (c.eval ⟨0, 0, 0⟩) (s.terms ⟨0, 0, 0⟩) &&
    sameRow4 (c.eval ⟨1, 0, 0⟩) (s.terms ⟨1, 0, 0⟩) &&
    sameRow4 (c.eval ⟨0, 1, 0⟩) (s.terms ⟨0, 1, 0⟩) &&
    sameRow4 (c.eval ⟨0, 0, 1⟩) (s.terms ⟨0, 0, 1⟩)

private theorem addSparsePos4_sound (x : Nat → ℝ) (ps : SparseRow) (t t' : Accum4)
    (hw : wf4 5 t) (h : addSparsePos4 ps t = some t') :
    wf4 5 t' ∧ eval4 x 5 0 1 t' = eval4 x 5 0 1 t + sparseValue ps x := by
  induction ps generalizing t with
  | nil =>
    simp only [addSparsePos4, Option.some.injEq] at h
    subst h
    exact ⟨hw, by simp [sparseValue]⟩
  | cons p ps ih =>
    rcases p with ⟨k, c⟩
    simp only [addSparsePos4] at h
    cases hb : Nat.ble k 1023 with
    | false => simp only [hb] at h; cases h
    | true =>
      simp only [hb] at h
      have hk : k < 1024 := by have := Nat.le_of_ble_eq_true hb; omega
      cases c with
      | ofNat n =>
        obtain ⟨hw1, he1⟩ := addPosL5_sound x k n t hk hw
        obtain ⟨hw2, he2⟩ := ih (addPosL5 k n t) hw1 h
        refine ⟨hw2, ?_⟩
        simp only [sparseValue, List.map_cons, List.sum_cons, Int.ofNat_eq_natCast, Int.cast_natCast] at he2 ⊢
        linarith
      | negSucc n =>
        obtain ⟨hw1, he1⟩ := addNegL5_sound x k (Nat.add n 1) t hk hw
        obtain ⟨hw2, he2⟩ := ih (addNegL5 k (Nat.add n 1) t) hw1 h
        refine ⟨hw2, ?_⟩
        simp only [sparseValue, List.map_cons, List.sum_cons, Int.cast_negSucc, Nat.add_eq, Nat.cast_add, Nat.cast_one] at he1 he2 ⊢
        linarith

private theorem addSparseNeg4_sound (x : Nat → ℝ) (ps : SparseRow) (t t' : Accum4)
    (hw : wf4 5 t) (h : addSparseNeg4 ps t = some t') :
    wf4 5 t' ∧ eval4 x 5 0 1 t' = eval4 x 5 0 1 t - sparseValue ps x := by
  induction ps generalizing t with
  | nil =>
    simp only [addSparseNeg4, Option.some.injEq] at h
    subst h
    exact ⟨hw, by simp [sparseValue]⟩
  | cons p ps ih =>
    rcases p with ⟨k, c⟩
    simp only [addSparseNeg4] at h
    cases hb : Nat.ble k 1023 with
    | false => simp only [hb] at h; cases h
    | true =>
      simp only [hb] at h
      have hk : k < 1024 := by have := Nat.le_of_ble_eq_true hb; omega
      cases c with
      | ofNat n =>
        obtain ⟨hw1, he1⟩ := addNegL5_sound x k n t hk hw
        obtain ⟨hw2, he2⟩ := ih (addNegL5 k n t) hw1 h
        refine ⟨hw2, ?_⟩
        simp only [sparseValue, List.map_cons, List.sum_cons, Int.ofNat_eq_natCast, Int.cast_natCast] at he2 ⊢
        linarith
      | negSucc n =>
        obtain ⟨hw1, he1⟩ := addPosL5_sound x k (Nat.add n 1) t hk hw
        obtain ⟨hw2, he2⟩ := ih (addPosL5 k (Nat.add n 1) t) hw1 h
        refine ⟨hw2, ?_⟩
        simp only [sparseValue, List.map_cons, List.sum_cons, Int.cast_negSucc, Nat.add_eq, Nat.cast_add, Nat.cast_one] at he1 he2 ⊢
        linarith

private theorem sameRow4_value {a b : SparseRow} (h : sameRow4 a b = true) (x : Nat → ℝ) :
    sparseValue a x = sparseValue b x := by
  unfold sameRow4 at h
  cases h1 : addSparsePos4 a .empty with
  | none => simp only [h1] at h; cases h
  | some t1 =>
    simp only [h1] at h
    cases h2 : addSparseNeg4 b t1 with
    | none => simp only [h2] at h; cases h
    | some t2 =>
      simp only [h2] at h
      obtain ⟨hw1, he1⟩ := addSparsePos4_sound x a .empty t1 trivial h1
      obtain ⟨_, he2⟩ := addSparseNeg4_sound x b t1 t2 hw1 h2
      have hz := allZero4_sound x 5 0 1 t2 h
      have h0 : eval4 x 5 0 1 .empty = 0 := rfl
      linarith

public theorem checkCompiledOrd_sound (c : CompiledPN) (s : OrdinarySource) (diag gen : KLCap)
    (h : checkCompiledOrd c s diag gen = true) :
    c.wf = true ∧ ∀ p x, sparseValue (c.eval p) x = sparseValue (s.terms p diag gen) x := by
  unfold checkCompiledOrd at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases c with
  | fixed pos neg =>
    simp only [Bool.and_eq_true] at h
    intro p x
    have hnc : s.terms p diag gen = s.terms ⟨0, 0, 0⟩ diag gen := by
      cases s with
      | rule n col w => exact witnessNoCyclic_terms (ordinarySyntax #[] n col) w h.2.1 p
      | inverse _ => rfl
    rw [hnc]
    exact sameRow4_value h.2.2 x
  | affine p0 n0 pA nA pB nB pD nD =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, ⟨⟨⟨h0, hA⟩, hB⟩, hD⟩⟩ := h
    intro p x
    rw [compiled_eval_affine, ordinary_terms_affine,
      sameRow4_value h0 x, sameRow4_value hA x, sameRow4_value hB x, sameRow4_value hD x]

public theorem checkCompiledSh_sound (c : CompiledPN) (s : SharedSource)
    (h : checkCompiledSh c s = true) :
    c.wf = true ∧ ∀ p x, sparseValue (c.eval p) x = sparseValue (s.terms p) x := by
  unfold checkCompiledSh at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases c with
  | fixed pos neg =>
    simp only [Bool.and_eq_true] at h
    intro p x
    have hnc : s.terms p = s.terms ⟨0, 0, 0⟩ := by
      cases s with
      | rule n w => exact witnessNoCyclic_terms (sharedSyntax #[] #[] n) w h.2.1 p
      | drop _ _ _ => rfl
      | cluster u _ _ _ => cases u <;> rfl
    rw [hnc]
    exact sameRow4_value h.2.2 x
  | affine p0 n0 pA nA pB nB pD nD =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, ⟨⟨⟨h0, hA⟩, hB⟩, hD⟩⟩ := h
    intro p x
    rw [compiled_eval_affine, shared_terms_affine,
      sameRow4_value h0 x, sameRow4_value hA x, sameRow4_value hB x, sameRow4_value hD x]

private theorem stepV3B_sound (x : Nat → ℝ)
    (ordGet shGet : Nat → Option CompiledPN) (cGet : Nat → Option KLCurvePoint)
    (hord : ∀ i c, ordGet i = some c → c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) x)
    (hsh  : ∀ i c, shGet i = some c → c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) x)
    (hc   : ∀ i p, cGet i = some p → ∃ j : Fin klCurve.size, klCurve[j] = p)
    (chunk : List (Nat × Bool × Nat × Nat)) (acc acc1 : Accum4) (hw : wf4 5 acc)
    (hstep : stepV3B ordGet shGet cGet acc chunk = some acc1) :
    wf4 5 acc1 ∧ eval4 x 5 0 1 acc ≤ eval4 x 5 0 1 acc1 := by
  induction chunk generalizing acc with
  | nil =>
    simp only [stepV3B, Option.some.injEq] at hstep
    subst hstep
    exact ⟨hw, le_rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨w, isSh, srcIdx, curveIdx⟩
    simp only [stepV3B] at hstep
    cases hp : cGet curveIdx with
    | none => simp only [hp] at hstep; cases hstep
    | some p =>
      simp only [hp] at hstep
      obtain ⟨j, rfl⟩ := hc curveIdx p hp
      cases isSh with
      | true =>
        simp only [ite_true] at hstep
        cases hs : shGet srcIdx with
        | none => simp only [hs] at hstep; cases hstep
        | some c =>
          simp only [hs] at hstep
          obtain ⟨hwf, hnn⟩ := hsh srcIdx c hs
          obtain ⟨hw1, he1⟩ := addPN_sound x w klCurve[j] c acc hwf hw
          obtain ⟨hw2, hle2⟩ := ih _ hw1 hstep
          exact ⟨hw2, by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (hnn j); linarith⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hstep
        cases ho : ordGet srcIdx with
        | none => simp only [ho] at hstep; cases hstep
        | some c =>
          simp only [ho] at hstep
          obtain ⟨hwf, hnn⟩ := hord srcIdx c ho
          obtain ⟨hw1, he1⟩ := addPN_sound x w klCurve[j] c acc hwf hw
          obtain ⟨hw2, hle2⟩ := ih _ hw1 hstep
          exact ⟨hw2, by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (hnn j); linarith⟩

private theorem goV3B_sound (x : Nat → ℝ)
    (ordGet shGet : Nat → Option CompiledPN) (cGet : Nat → Option KLCurvePoint)
    (hord : ∀ i c, ordGet i = some c → c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) x)
    (hsh  : ∀ i c, shGet i = some c → c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) x)
    (hc   : ∀ i p, cGet i = some p → ∃ j : Fin klCurve.size, klCurve[j] = p)
    (chunks : List (List (Nat × Bool × Nat × Nat))) (acc : Accum4) (hw : wf4 5 acc)
    (hgo : goV3B ordGet shGet cGet acc chunks = true) :
    eval4 x 5 0 1 acc ≤ 0 := by
  induction chunks generalizing acc with
  | nil =>
    simp only [goV3B] at hgo
    exact le_of_eq (allZero4_sound x 5 0 1 acc hgo)
  | cons chunk rest ih =>
    simp only [goV3B] at hgo
    cases hs : stepV3B ordGet shGet cGet acc chunk with
    | none => simp only [hs] at hgo; cases hgo
    | some t1 =>
      simp only [hs] at hgo
      obtain ⟨hw1, hle1⟩ := stepV3B_sound x ordGet shGet cGet hord hsh hc chunk acc t1 hw hs
      obtain ⟨hwp, hep⟩ := prune4_sound x 5 0 1 t1 hw1
      have hpr : eval4 x 5 0 1 (prune4 t1) ≤ 0 := by
        cases hp : prune4 t1 with
        | empty =>
          simp only [hp] at hgo hwp ⊢
          exact ih .empty hwp hgo
        | leaf p n =>
          simp only [hp] at hgo hwp ⊢
          exact ih (.leaf p n) hwp hgo
        | node4 a b c e =>
          simp only [hp] at hgo hwp ⊢
          exact ih (.node4 a b c e) hwp hgo
      linarith

public theorem checkV3B_sound (x : Nat → ℝ)
    (ordGet shGet : Nat → Option CompiledPN) (cGet : Nat → Option KLCurvePoint)
    (hord : ∀ i c, ordGet i = some c → c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) x)
    (hsh  : ∀ i c, shGet i = some c → c.wf = true ∧ ∀ j : Fin klCurve.size, 0 ≤ sparseValue (c.eval klCurve[j]) x)
    (hc   : ∀ i p, cGet i = some p → ∃ j : Fin klCurve.size, klCurve[j] = p)
    (dVal axVal bsVal w0 : Nat) (hw0 : 0 < w0)
    (chunks : List (List (Nat × Bool × Nat × Nat)))
    (hchk : checkV3B ordGet shGet cGet dVal axVal bsVal w0 chunks = true) :
    sparseValue [(0, (dVal : Int)), (1, -(axVal : Int)), (2, -(bsVal : Int))] x ≤ 0 := by
  unfold checkV3B at hchk
  obtain ⟨w1, e1⟩ := addPosL5_sound x 0 (Nat.mul w0 dVal) .empty (by omega) trivial
  obtain ⟨w2, e2⟩ := addNegL5_sound x 1 (Nat.mul w0 axVal) _ (by omega) w1
  obtain ⟨w3, e3⟩ := addNegL5_sound x 2 (Nat.mul w0 bsVal) _ (by omega) w2
  have hle := goV3B_sound x ordGet shGet cGet hord hsh hc chunks _ w3 hchk
  have h0 : eval4 x 5 0 1 .empty = 0 := rfl
  rw [e3, e2, e1, h0] at hle
  simp only [Nat.mul_eq, Nat.cast_mul] at hle
  have hmul : (w0 : ℝ) * sparseValue [(0, (dVal : Int)), (1, -(axVal : Int)), (2, -(bsVal : Int))] x ≤ 0 := by
    simp only [sparseValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_natCast, Int.cast_neg, add_zero]
    linarith
  exact nonpos_of_mul_nonpos_right hmul (by exact_mod_cast hw0)

private theorem innerVal_one {G : Type} [Fintype G] [AddCommGroup G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ) :
    innerVal w F τ 1 = cyclicX w F := by
  simp [innerVal]

private theorem innerVal_two {G : Type} [Fintype G] [AddCommGroup G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ) :
    innerVal w F τ 2 = cyclicS w F / 2 := by
  simp [innerVal]

public theorem finish_inner_branch {T : Type} [Fintype T] [AddCommGroup T] [Module (ZMod 2) T]
    (τ : StdSimplex ℝ T → ℝ) (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T)
    (idx : Nat) (hlt : idx < klCurve.size)
    (pt : KLCurvePoint) (hpt : klCurve[idx]? = some pt)
    (d ax bs : Nat)
    (hle : sparseValue [(0, (d : Int)), (1, -(ax : Int)), (2, -(bs : Int))] (innerVal w F τ) ≤ 0)
    (hd : 0 < d) (hpd : 0 < pt.den) (hrd : 0 < rhoMax.den)
    (hx_le : ax * pt.den * rhoMax.den ≤ d * rhoMax.num * pt.a)
    (hs_le : bs * pt.den * rhoMax.den ≤ 2 * d * rhoMax.num * pt.b) :
    minimumCost τ ≤ 2 * meanCost τ w F +
      rhoMax.value * klCurve[(⟨idx, hlt⟩ : Fin klCurve.size)].charge (cyclicX w F) (cyclicS w F) := by
  rw [arr_fin_eq hpt hlt]
  unfold KLCurvePoint.charge KLCap.value
  simp only [sparseValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    innerVal_obj, innerVal_one, innerVal_two, add_zero,
    Int.cast_natCast, Int.cast_neg] at hle
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpd' : (0 : ℝ) < pt.den := by exact_mod_cast hpd
  have hrd' : (0 : ℝ) < rhoMax.den := by exact_mod_cast hrd
  have hx0 : 0 ≤ cyclicX w F := cyclicX_nonneg w F
  have hs0 : 0 ≤ cyclicS w F := cyclicS_nonneg w F
  have hcx : (ax : ℝ) / d ≤ ((rhoMax.num : ℝ) / rhoMax.den) * ((pt.a : ℝ) / pt.den) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hd' (mul_pos hrd' hpd')]
    have hxR : (ax : ℝ) * pt.den * rhoMax.den ≤ (d : ℝ) * rhoMax.num * pt.a := by exact_mod_cast hx_le
    linarith
  have hcs : (bs : ℝ) / (2 * d) ≤ ((rhoMax.num : ℝ) / rhoMax.den) * ((pt.b : ℝ) / pt.den) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * d) (mul_pos hrd' hpd')]
    have hsR : (bs : ℝ) * pt.den * rhoMax.den ≤ 2 * (d : ℝ) * rhoMax.num * pt.b := by exact_mod_cast hs_le
    linarith
  have hcomb : (d : ℝ) * (minimumCost τ - 2 * meanCost τ w F) ≤
      (ax : ℝ) * cyclicX w F + (bs : ℝ) * (cyclicS w F / 2) := by
    linarith
  have hdiv : minimumCost τ - 2 * meanCost τ w F ≤
      ((ax : ℝ) / d) * cyclicX w F + ((bs : ℝ) / (2 * d)) * cyclicS w F := by
    have hq := (le_div_iff₀ hd').2 (by linarith : (minimumCost τ - 2 * meanCost τ w F) * (d : ℝ) ≤ (ax : ℝ) * cyclicX w F + (bs : ℝ) * (cyclicS w F / 2))
    have heq : ((ax : ℝ) * cyclicX w F + (bs : ℝ) * (cyclicS w F / 2)) / d =
        ((ax : ℝ) / d) * cyclicX w F + ((bs : ℝ) / (2 * d)) * cyclicS w F := by
      field_simp [hd'.ne']
    linarith
  have hxm := mul_le_mul_of_nonneg_right hcx hx0
  have hsm := mul_le_mul_of_nonneg_right hcs hs0
  have hrhs : ((rhoMax.num : ℝ) / rhoMax.den) *
        ((pt.a : ℝ) / pt.den * cyclicX w F + (pt.b : ℝ) / pt.den * cyclicS w F) =
      ((rhoMax.num : ℝ) / rhoMax.den) * ((pt.a : ℝ) / pt.den) * cyclicX w F +
      ((rhoMax.num : ℝ) / rhoMax.den) * ((pt.b : ℝ) / pt.den) * cyclicS w F := by
    ring
  linarith

end MartonPFR.CertInner
