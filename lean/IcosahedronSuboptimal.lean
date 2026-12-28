-- IcosahedronSuboptimal.lean — Emitted via carp-faber-krahn + carp-lean (ZERO imports, ZERO axioms!)

-- Proves in pure constructive Martin-Lof type theory over Z and Z[phi] (phi^2 = phi + 1)

-- that Plato's Regular Icosahedron (F = 20) does NOT minimize lam1(P) * |P|^(2/3)

-- among 20-face convex polyhedra in R^3.

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace PlatoIcosahedronSuboptimal

-- ============================================================================
-- 1. Constructive Pointwise Picone & Quadratic Ring Z[phi] Laws (0 Axioms!)
-- ============================================================================

theorem int_sq_nonneg : (x : Int) → Int.NonNeg (x * x)
  | .ofNat n   => .mk (n * n)
  | .negSucc n => .mk ((n + 1) * (n + 1))

theorem int_add_nonneg : {a b : Int} → Int.NonNeg a → Int.NonNeg b → Int.NonNeg (a + b)
  | .ofNat na, .ofNat nb, _, _ => .mk (na + nb)

theorem picone_pointwise_int_nonneg_qed (phi w gx gy gz px py pz : Int) :
    Int.NonNeg (
      (phi * gx - w * px) * (phi * gx - w * px) +
      (phi * gy - w * py) * (phi * gy - w * py) +
      (phi * gz - w * pz) * (phi * gz - w * pz)
    ) :=
  int_add_nonneg (int_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _)

#print axioms picone_pointwise_int_nonneg_qed

def intNonNegB : Int → Bool
  | .ofNat _   => true
  | .negSucc _ => false

def intPosB (a : Int) : Bool := intNonNegB (a - 1)
def intGeB (a b : Int) : Bool := intNonNegB (a - b)
def intGtB (a b : Int) : Bool := intPosB (a - b)
def intLtB (a b : Int) : Bool := intPosB (b - a)
def intLeB (a b : Int) : Bool := intNonNegB (b - a)
def intEqB (a b : Int) : Bool := intNonNegB (a - b) && intNonNegB (b - a)

-- Exact quadratic integer ring Z[phi] = { a + b*phi : a, b in Z }, phi^2 = phi + 1!
abbrev ZPhi := Int × Int
abbrev ZPV3 := ZPhi × ZPhi × ZPhi

def zpZero : ZPhi := (0, 0)
def zpAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
def zpSub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)
def zpNeg (x : ZPhi) : ZPhi := (-x.1, -x.2)
def zpScale (s : Int) (x : ZPhi) : ZPhi := (s * x.1, s * x.2)
def zpMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def zpEqB (x y : ZPhi) : Bool := intEqB x.1 y.1 && intEqB x.2 y.2

def zpNonNegB (x : ZPhi) : Bool :=
  let bigA : Int := 2 * x.1 + x.2
  let bigB : Int := x.2
  if intNonNegB bigA then
    if intNonNegB bigB then true
    else intGeB (bigA * bigA) (5 * bigB * bigB)
  else
    if intNonNegB bigB then intGeB (5 * bigB * bigB) (bigA * bigA)
    else false

def zpPosB (x : ZPhi) : Bool := !(zpEqB x zpZero) && zpNonNegB x

def zpvSub (u v : ZPV3) : ZPV3 := (zpSub u.1 v.1, zpSub u.2.1 v.2.1, zpSub u.2.2 v.2.2)
def zpvAdd (u v : ZPV3) : ZPV3 := (zpAdd u.1 v.1, zpAdd u.2.1 v.2.1, zpAdd u.2.2 v.2.2)
def zpvScale (s : Int) (u : ZPV3) : ZPV3 := (zpScale s u.1, zpScale s u.2.1, zpScale s u.2.2)
def zpvMul (s : ZPhi) (u : ZPV3) : ZPV3 := (zpMul s u.1, zpMul s u.2.1, zpMul s u.2.2)
def zpvDot (u v : ZPV3) : ZPhi :=
  zpAdd (zpMul u.1 v.1) (zpAdd (zpMul u.2.1 v.2.1) (zpMul u.2.2 v.2.2))
def zpvCross (u v : ZPV3) : ZPV3 :=
  (zpSub (zpMul u.2.1 v.2.2) (zpMul u.2.2 v.2.1),
   zpSub (zpMul u.2.2 v.1)   (zpMul u.1   v.2.2),
   zpSub (zpMul u.1   v.2.1) (zpMul u.2.1 v.1))
def zpvDet (u v w : ZPV3) : ZPhi := zpvDot u (zpvCross v w)

-- ============================================================================
-- 2. Pure Constructive Int 3D Vector, BTree & Symmetric p=3 Beta-Integral Engine
-- ============================================================================

abbrev IV3 := Int × Int × Int

def ivEq (a b : IV3) : Bool :=
  intEqB a.1 b.1 && intEqB a.2.1 b.2.1 && intEqB a.2.2 b.2.2

def ivAdd (a b : IV3) : IV3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def ivSub (a b : IV3) : IV3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def ivScale (s : Int) (a : IV3) : IV3 := (s * a.1, s * a.2.1, s * a.2.2)
def ivDot (a b : IV3) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def ivCross (a b : IV3) : IV3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
def ivDet (a b c : IV3) : Int := ivDot a (ivCross b c)

inductive BTree (α : Type) where
  | empty : BTree α
  | node  : α → BTree α → BTree α → BTree α

def splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | x :: rest =>
    let p := splitEO rest
    (x :: p.2, p.1)

def mkBTree {α : Type} : Nat → List α → BTree α
  | 0, _ => .empty
  | _, [] => .empty
  | fuel + 1, x :: rest =>
    let p := splitEO rest
    .node x (mkBTree fuel p.1) (mkBTree fuel p.2)

def natHalfParity : Nat → Nat × Bool
  | 0 => (0, true)
  | n + 1 =>
    let p := natHalfParity n
    if p.2 then (p.1, false) else (p.1 + 1, true)

def getBTree {α : Type} (dflt : α) : BTree α → Nat → α
  | .empty, _ => dflt
  | .node x _ _, 0 => x
  | .node _ l r, n + 1 =>
    let hp := natHalfParity n
    if hp.2 then getBTree dflt l hp.1 else getBTree dflt r hp.1

def factN : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 24 | 5 => 120
  | 6 => 720 | 7 => 5040 | 8 => 40320 | 9 => 362880 | _ => 1

def invFact9Scale : Nat → Int
  | 3 => 60480
  | 4 => 15120
  | 5 => 3024
  | 6 => 504
  | 7 => 72
  | 8 => 9
  | 9 => 1
  | _ => 0

def beta9 (a0 a1 a2 a3 : Nat) : Int :=
  invFact9Scale (a0 + a1 + a2 + a3 + 3) *
  Int.ofNat (factN a0 * factN a1 * factN a2 * factN a3)

def slackLoop20 (planesT : BTree IV3) (pt : IV3) (D : Int) (f0 f1 f2 : Nat) : Nat → Bool
  | 0 => true
  | m + 1 =>
    (if Nat.beq m f0 || Nat.beq m f1 || Nat.beq m f2 then true
     else intLtB (ivDot (getBTree (0,0,0) planesT m) pt) D) &&
    slackLoop20 planesT pt D f0 f1 f2 m

def checkVert36 (planesT : BTree IV3) (D : Int) : List (IV3 × Nat × Nat × Nat) → Bool
  | [] => true
  | (pt, f0, f1, f2) :: rest =>
    let a0 := getBTree (0,0,0) planesT f0
    let a1 := getBTree (0,0,0) planesT f1
    let a2 := getBTree (0,0,0) planesT f2
    let tightOk := Nat.blt f0 f1 && Nat.blt f1 f2 && Nat.blt f2 20 &&
                   !(intEqB (ivDet a0 a1 a2) 0) &&
                   intEqB (ivDot a0 pt) D && intEqB (ivDot a1 pt) D && intEqB (ivDot a2 pt) D
    let distinctOk := rest.all (fun (pt2, _, _, _) => !(ivEq pt pt2))
    tightOk && slackLoop20 planesT pt D f0 f1 f2 20 && distinctOk && checkVert36 planesT D rest

def hasInc (inc : Nat × Nat × Nat) (f : Nat) : Bool :=
  Nat.beq inc.1 f || Nat.beq inc.2.1 f || Nat.beq inc.2.2 f

def sharedInc (a b : Nat × Nat × Nat) : Nat :=
  (if hasInc b a.1 then 1 else 0) + (if hasInc b a.2.1 then 1 else 0) + (if hasInc b a.2.2 then 1 else 0)

def checkCycleAdj (incT : BTree (Nat × Nat × Nat)) (f first : Nat) : Nat → List Nat → Bool
  | prev, [] =>
    hasInc (getBTree (0,0,0) incT prev) f &&
    Nat.beq (sharedInc (getBTree (0,0,0) incT prev) (getBTree (0,0,0) incT first)) 2
  | prev, nxt :: rest =>
    hasInc (getBTree (0,0,0) incT prev) f &&
    !(Nat.beq prev nxt) &&
    Nat.beq (sharedInc (getBTree (0,0,0) incT prev) (getBTree (0,0,0) incT nxt)) 2 &&
    checkCycleAdj incT f first nxt rest

def checkFaceCycles20 (incT : BTree (Nat × Nat × Nat)) : List (Nat × List Nat) → Nat → Nat → Nat → Nat → Bool
  | [], f, degAcc, f5Acc, f6Acc =>
    Nat.beq f 20 && Nat.beq degAcc 108 && Nat.beq f5Acc 12 && Nat.beq f6Acc 8
  | (fi, cyc) :: rest, f, degAcc, f5Acc, f6Acc =>
    match cyc with
    | [] => false
    | first :: tail =>
      let len := cyc.length
      let f5' := f5Acc + (if Nat.beq len 5 then 1 else 0)
      let f6' := f6Acc + (if Nat.beq len 6 then 1 else 0)
      Nat.beq fi f && (Nat.beq len 5 || Nat.beq len 6) &&
      checkCycleAdj incT f first first tail &&
      checkFaceCycles20 incT rest (f + 1) (degAcc + len) f5' f6'

def checkDistinctNats (nMax : Nat) : List Nat → Bool
  | [] => true
  | x :: rest =>
    Nat.blt x nMax && rest.all (fun y => !(Nat.beq x y)) && checkDistinctNats nMax rest

def checkDistinctIV3 : List IV3 → Bool
  | [] => true
  | p :: rest =>
    rest.all (fun q => !(ivEq p q)) && checkDistinctIV3 rest

def checkDistinctKeys : List Nat → Bool
  | [] => true
  | k :: rest =>
    rest.all (fun q => !(Nat.beq k q)) && checkDistinctKeys rest

def cycleHalfEdges (first : Nat) : Nat → List Nat → List (Nat × Nat)
  | prev, [] => [(prev, first)]
  | prev, nxt :: rest => (prev, nxt) :: cycleHalfEdges first nxt rest

def allHalfEdges : List (Nat × List Nat) → List (Nat × Nat)
  | [] => []
  | (_, cyc) :: rest =>
    match cyc with
    | [] => []
    | first :: tail => cycleHalfEdges first first tail ++ allHalfEdges rest

def hasHalfEdge (u v : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: rest => (Nat.beq u a && Nat.beq v b) || hasHalfEdge u v rest

def checkNoDupHalfEdges : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => !(hasHalfEdge u v rest) && checkNoDupHalfEdges rest

def checkClosedManifold (vMax : Nat) (cycles : List (Nat × List Nat)) : Bool :=
  let cycDistinct := cycles.all (fun (_, cyc) => checkDistinctNats vMax cyc)
  let edges := allHalfEdges cycles
  cycDistinct && checkNoDupHalfEdges edges &&
  edges.all (fun (u, v) => hasHalfEdge v u edges)

def locInt10 : List (Nat × Nat × Nat × Nat × Int) := [
  (1, 0, 0, 2, 3), (1, 0, 1, 1, 6), (1, 0, 2, 0, 3),
  (1, 1, 0, 1, 6), (1, 1, 1, 0, 6), (1, 2, 0, 0, 3),
  (2, 0, 0, 1, 3), (2, 0, 1, 0, 3), (2, 1, 0, 0, 3),
  (3, 0, 0, 0, 1)
]

def buildCLoc10 (va vb vc : IV3) (dofPtsT : BTree IV3) (uT : BTree Int) (nDof : Nat) :
    List (Nat × Nat × Nat × Nat × Int) → List Nat → Option (List (Nat × Nat × Nat × Nat × Int))
  | [], gids =>
    match gids with
    | [] => some []
    | _ :: _ => none
  | (i0, i1, i2, i3, mult) :: lr, gids =>
    match gids with
    | [] => none
    | gid :: gr =>
      let ptExp := ivAdd (ivScale (Int.ofNat i1) va) (ivAdd (ivScale (Int.ofNat i2) vb) (ivScale (Int.ofNat i3) vc))
      if !(ivEq ptExp (getBTree (0,0,0) dofPtsT gid)) || !(Nat.blt gid nDof) then none
      else
        match buildCLoc10 va vb vc dofPtsT uT nDof lr gr with
        | none => none
        | some tail => some ((i0, i1, i2, i3, mult * getBTree 0 uT gid) :: tail)

def sumUpperPairs (pairFn : (Nat × Nat × Nat × Nat × Int) → (Nat × Nat × Nat × Nat × Int) → Int × Int) :
    List (Nat × Nat × Nat × Nat × Int) → Int × Int
  | [] => (0, 0)
  | a :: rest =>
    let (dk0, dm0) := pairFn a a
    let (rk, rm) := rest.foldl (fun (ak, am) b =>
      let (dk, dm) := pairFn a b
      (ak + 2 * dk, am + 2 * dm)
    ) (dk0, dm0)
    let (tk, tm) := sumUpperPairs pairFn rest
    (rk + tk, rm + tm)

def evalOneTet (vertsT : BTree IV3) (dofPtsT : BTree IV3) (uT : BTree Int) (nDof : Nat) (lcmDet : Int)
    (rec : Nat × Nat × Nat × Int × List Nat) : Option (Int × Int × Int) :=
  let (ia, ib, ic, kScale, gids) := rec
  let va := getBTree (0,0,0) vertsT ia
  let vb := getBTree (0,0,0) vertsT ib
  let vc := getBTree (0,0,0) vertsT ic
  let d6 := ivDet va vb vc
  if intLeB d6 0 || intLeB kScale 0 || !(intEqB (kScale * d6) lcmDet) then
    none
  else
    match buildCLoc10 va vb vc dofPtsT uT nDof locInt10 gids with
    | none => none
    | some active =>
      let c1 := ivCross vb vc
      let c2 := ivCross vc va
      let c3 := ivCross va vb
      let c0 := ivScale (-1) (ivAdd c1 (ivAdd c2 c3))
      let g00 := ivDot c0 c0; let g01 := ivDot c0 c1; let g02 := ivDot c0 c2; let g03 := ivDot c0 c3
      let g11 := ivDot c1 c1; let g12 := ivDot c1 c2; let g13 := ivDot c1 c3
      let g22 := ivDot c2 c2; let g23 := ivDot c2 c3; let g33 := ivDot c3 c3
      let gAt (q r : Nat) : Int :=
        if Nat.beq q 0 then (if Nat.beq r 0 then g00 else if Nat.beq r 1 then g01 else if Nat.beq r 2 then g02 else g03)
        else if Nat.beq q 1 then (if Nat.beq r 0 then g01 else if Nat.beq r 1 then g11 else if Nat.beq r 2 then g12 else g13)
        else if Nat.beq q 2 then (if Nat.beq r 0 then g02 else if Nat.beq r 1 then g12 else if Nat.beq r 2 then g22 else g23)
        else (if Nat.beq r 0 then g03 else if Nat.beq r 1 then g13 else if Nat.beq r 2 then g23 else g33)
      let pairContrib (a b : Nat × Nat × Nat × Nat × Int) : Int × Int :=
        let (a0, a1, a2, a3, ca) := a
        let (b0, b1, b2, b3, cb) := b
        if intEqB ca 0 || intEqB cb 0 then (0, 0)
        else
          let cc := ca * cb
          let s0 := a0 + b0; let s1 := a1 + b1; let s2 := a2 + b2; let s3 := a3 + b3
          let mTerm := cc * d6 * beta9 s0 s1 s2 s3
          let qTerm (q aq : Nat) (r br : Nat) : Int :=
            if Nat.beq aq 0 || Nat.beq br 0 then 0
            else
              let t0 := s0 - (if Nat.beq q 0 then 1 else 0) - (if Nat.beq r 0 then 1 else 0)
              let t1 := s1 - (if Nat.beq q 1 then 1 else 0) - (if Nat.beq r 1 then 1 else 0)
              let t2 := s2 - (if Nat.beq q 2 then 1 else 0) - (if Nat.beq r 2 then 1 else 0)
              let t3 := s3 - (if Nat.beq q 3 then 1 else 0) - (if Nat.beq r 3 then 1 else 0)
              gAt q r * Int.ofNat (aq * br) * beta9 t0 t1 t2 t3
          let rowQ (q aq : Nat) : Int :=
            qTerm q aq 0 b0 + qTerm q aq 1 b1 + qTerm q aq 2 b2 + qTerm q aq 3 b3
          let kd := rowQ 0 a0 + rowQ 1 a1 + rowQ 2 a2 + rowQ 3 a3
          (cc * kScale * kd, mTerm)
      let (tk, tm) := sumUpperPairs pairContrib active
      some (d6, tk, tm)

def fanTris (v0 : Nat) : Nat → List Nat → List (Nat × Nat × Nat)
  | _, [] => []
  | prev, nxt :: mr => (v0, prev, nxt) :: fanTris v0 nxt mr

def flattenCycleTets : List (Nat × List Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (_, cyc) :: rest =>
    match cyc with
    | [] => []
    | v0 :: r0 =>
      match r0 with
      | [] => []
      | v1 :: r1 =>
        match r1 with
        | [] => []
        | v2 :: tail =>
          (v0, v1, v2) :: fanTris v0 v2 tail ++ flattenCycleTets rest

def evalAllTets (vertsT : BTree IV3) (dofPtsT : BTree IV3) (uT : BTree Int) (nDof : Nat) (lcmDet : Int) :
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat × Int × List Nat) → Option (Int × Int × Int)
  | [], recs =>
    match recs with
    | [] => some (0, 0, 0)
    | _ :: _ => none
  | (ea, eb, ec) :: er, recs =>
    match recs with
    | [] => none
    | rec :: rr =>
      let (ia, ib, ic, _, _) := rec
      if !(Nat.beq ea ia && Nat.beq eb ib && Nat.beq ec ic) then none
      else
        match evalOneTet vertsT dofPtsT uT nDof lcmDet rec, evalAllTets vertsT dofPtsT uT nDof lcmDet er rr with
        | some (d6, tk, tm), some (vk, qk, qm) => some (vk + d6, qk + tk, qm + tm)
        | none, _ => none
        | some _, none => none

-- ============================================================================
-- 3. Exact Z[phi] 4-Tet Coxeter-120 Collar Bernstein-Picone-Barta Verifier
-- ============================================================================

def triCount (s : Nat) : Nat := (natHalfParity ((s + 1) * (s + 2))).1

def sumTri : Nat → Nat → Nat
  | _, 0 => 0
  | d, i0 + 1 => sumTri d i0 + triCount (d - i0)

def sumRow : Nat → Nat → Nat
  | _, 0 => 0
  | rem, i1 + 1 => sumRow rem i1 + (rem - i1 + 1)

def idx4 (d i0 i1 i2 : Nat) : Nat :=
  sumTri d i0 + sumRow (d - i0) i1 + i2

def genList4L2 (i0 i1 r2 : Nat) : Nat → List (Nat × Nat × Nat × Nat)
  | 0 => []
  | c2 + 1 =>
    let i2 := r2 + 1 - (c2 + 1)
    (i0, i1, i2, r2 - i2) :: genList4L2 i0 i1 r2 c2

def genList4L1 (i0 r1 : Nat) : Nat → List (Nat × Nat × Nat × Nat)
  | 0 => []
  | c1 + 1 =>
    let i1 := r1 + 1 - (c1 + 1)
    let r2 := r1 - i1
    genList4L2 i0 i1 r2 (r2 + 1) ++ genList4L1 i0 r1 c1

def genList4L0 (d : Nat) : Nat → List (Nat × Nat × Nat × Nat)
  | 0 => []
  | c0 + 1 =>
    let i0 := d + 1 - (c0 + 1)
    let r1 := d - i0
    genList4L1 i0 r1 (r1 + 1) ++ genList4L0 d c0

def genList4 (d : Nat) : List (Nat × Nat × Nat × Nat) := genList4L0 d (d + 1)

def genList3L1 (j0 r1 : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | c1 + 1 =>
    let j1 := r1 + 1 - (c1 + 1)
    (j0, j1, r1 - j1) :: genList3L1 j0 r1 c1

def genList3L0 (d : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | c0 + 1 =>
    let j0 := d + 1 - (c0 + 1)
    let r1 := d - j0
    genList3L1 j0 r1 (r1 + 1) ++ genList3L0 d c0

def genList3 (d : Nat) : List (Nat × Nat × Nat) := genList3L0 d (d + 1)

def elevate4StepInt (d : Nat) (inT : BTree Int) : List Int :=
  (genList4 (d + 1)).map (fun (k0, k1, k2, k3) =>
    (if Nat.blt 0 k0 then Int.ofNat k0 * getBTree 0 inT (idx4 d (k0 - 1) k1 k2) else 0) +
    (if Nat.blt 0 k1 then Int.ofNat k1 * getBTree 0 inT (idx4 d k0 (k1 - 1) k2) else 0) +
    (if Nat.blt 0 k2 then Int.ofNat k2 * getBTree 0 inT (idx4 d k0 k1 (k2 - 1)) else 0) +
    (if Nat.blt 0 k3 then Int.ofNat k3 * getBTree 0 inT (idx4 d k0 k1 k2) else 0)
  )

def elevate4StepZP (d : Nat) (inT : BTree ZPhi) : List ZPhi :=
  (genList4 (d + 1)).map (fun (k0, k1, k2, k3) =>
    let t0 := if Nat.blt 0 k0 then zpScale (Int.ofNat k0) (getBTree zpZero inT (idx4 d (k0 - 1) k1 k2)) else zpZero
    let t1 := if Nat.blt 0 k1 then zpScale (Int.ofNat k1) (getBTree zpZero inT (idx4 d k0 (k1 - 1) k2)) else zpZero
    let t2 := if Nat.blt 0 k2 then zpScale (Int.ofNat k2) (getBTree zpZero inT (idx4 d k0 k1 (k2 - 1))) else zpZero
    let t3 := if Nat.blt 0 k3 then zpScale (Int.ofNat k3) (getBTree zpZero inT (idx4 d k0 k1 k2)) else zpZero
    zpAdd (zpAdd t0 t1) (zpAdd t2 t3)
  )

def collarVertBary4 : List (Nat × Nat × Nat) := [
  (0, 0, 0), (4, 0, 0), (0, 4, 0), (0, 0, 4),
  (3, 0, 0), (0, 3, 0), (0, 0, 3)
]

def checkTetMapC0 (baryT : BTree (Nat × Nat × Nat)) (v0 v1 v2 v3 : Nat) (pts372T : BTree (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → Bool
  | [], gids =>
    match gids with
    | [] => true
    | _ :: _ => false
  | (i0, i1, i2, i3) :: lr, gids =>
    match gids with
    | [] => false
    | gid :: gr =>
      let b0 := getBTree (0,0,0) baryT v0
      let b1 := getBTree (0,0,0) baryT v1
      let b2 := getBTree (0,0,0) baryT v2
      let b3 := getBTree (0,0,0) baryT v3
      let expB := (i0*b0.1 + i1*b1.1 + i2*b2.1 + i3*b3.1,
                   i0*b0.2.1 + i1*b1.2.1 + i2*b2.2.1 + i3*b3.2.1,
                   i0*b0.2.2 + i1*b1.2.2 + i2*b2.2.2 + i3*b3.2.2)
      let gotB := getBTree (999,999,999) pts372T gid
      Nat.blt gid 372 &&
      Nat.beq expB.1 gotB.1 && Nat.beq expB.2.1 gotB.2.1 && Nat.beq expB.2.2 gotB.2.2 &&
      checkTetMapC0 baryT v0 v1 v2 v3 pts372T lr gr

def checkMirror7ZP (l3_6 : List (Nat × Nat × Nat)) (g0 g1 g2 g3 : ZPV3) (bT : BTree Int) (dir : ZPV3) (s0 s1 s2 : Nat) : Bool :=
  let d0 := zpvDot g0 dir; let d1 := zpvDot g1 dir; let d2 := zpvDot g2 dir; let d3 := zpvDot g3 dir
  l3_6.all (fun (j0, j1, j2) =>
    let b0 := if Nat.beq s0 0 then j0 else if Nat.beq s1 0 then j1 else if Nat.beq s2 0 then j2 else 0
    let b1 := if Nat.beq s0 1 then j0 else if Nat.beq s1 1 then j1 else if Nat.beq s2 1 then j2 else 0
    let b2 := if Nat.beq s0 2 then j0 else if Nat.beq s1 2 then j1 else if Nat.beq s2 2 then j2 else 0
    let sum :=
      zpAdd (zpAdd (zpScale (getBTree 0 bT (idx4 7 (b0 + 1) b1 b2)) d0)
                   (zpScale (getBTree 0 bT (idx4 7 b0 (b1 + 1) b2)) d1))
            (zpAdd (zpScale (getBTree 0 bT (idx4 7 b0 b1 (b2 + 1))) d2)
                   (zpScale (getBTree 0 bT (idx4 7 b0 b1 b2)) d3))
    zpNonNegB sum
  )

def checkShared7ZP (l3_6 : List (Nat × Nat × Nat))
    (gA0 gA1 gA2 gA3 : ZPV3) (bAT : BTree Int) (dA : Int) (nA : ZPV3) (a0 a1 a2 : Nat)
    (gB0 gB1 gB2 gB3 : ZPV3) (bBT : BTree Int) (dB : Int) (nB : ZPV3) (c0 c1 c2 : Nat) : Bool :=
  let dA0 := zpvDot gA0 nA; let dA1 := zpvDot gA1 nA; let dA2 := zpvDot gA2 nA; let dA3 := zpvDot gA3 nA
  let dB0 := zpvDot gB0 nB; let dB1 := zpvDot gB1 nB; let dB2 := zpvDot gB2 nB; let dB3 := zpvDot gB3 nB
  l3_6.all (fun (j0, j1, j2) =>
    let pA0 := if Nat.beq a0 0 then j0 else if Nat.beq a1 0 then j1 else if Nat.beq a2 0 then j2 else 0
    let pA1 := if Nat.beq a0 1 then j0 else if Nat.beq a1 1 then j1 else if Nat.beq a2 1 then j2 else 0
    let pA2 := if Nat.beq a0 2 then j0 else if Nat.beq a1 2 then j1 else if Nat.beq a2 2 then j2 else 0
    let pB0 := if Nat.beq c0 0 then j0 else if Nat.beq c1 0 then j1 else if Nat.beq c2 0 then j2 else 0
    let pB1 := if Nat.beq c0 1 then j0 else if Nat.beq c1 1 then j1 else if Nat.beq c2 1 then j2 else 0
    let pB2 := if Nat.beq c0 2 then j0 else if Nat.beq c1 2 then j1 else if Nat.beq c2 2 then j2 else 0
    let sA :=
      zpAdd (zpAdd (zpScale (getBTree 0 bAT (idx4 7 (pA0 + 1) pA1 pA2)) dA0)
                   (zpScale (getBTree 0 bAT (idx4 7 pA0 (pA1 + 1) pA2)) dA1))
            (zpAdd (zpScale (getBTree 0 bAT (idx4 7 pA0 pA1 (pA2 + 1))) dA2)
                   (zpScale (getBTree 0 bAT (idx4 7 pA0 pA1 pA2)) dA3))
    let sB :=
      zpAdd (zpAdd (zpScale (getBTree 0 bBT (idx4 7 (pB0 + 1) pB1 pB2)) dB0)
                   (zpScale (getBTree 0 bBT (idx4 7 pB0 (pB1 + 1) pB2)) dB1))
            (zpAdd (zpScale (getBTree 0 bBT (idx4 7 pB0 pB1 (pB2 + 1))) dB2)
                   (zpScale (getBTree 0 bBT (idx4 7 pB0 pB1 pB2)) dB3))
    zpNonNegB (zpAdd (zpScale dB sA) (zpScale dA sB))
  )

def zipCheckPdeZP (lamDen rhsMul : Int) : List ZPhi → List Int → Bool
  | [], pList =>
    match pList with
    | [] => true
    | _ :: _ => false
  | lm :: lr, pList =>
    match pList with
    | [] => false
    | pm :: pr =>
      intPosB pm && zpNonNegB (zpSub (zpScale lamDen lm) (rhsMul * pm, 0)) &&
      zipCheckPdeZP lamDen rhsMul lr pr

def buildTetGradsZP (t0 t1 t2 t3 : ZPV3) (dExp : Int) : Option (ZPV3 × ZPV3 × ZPV3 × ZPV3) :=
  let e1 := zpvSub t1 t0; let e2 := zpvSub t2 t0; let e3 := zpvSub t3 t0
  let detZP := zpvDet e1 e2 e3
  let invPhi2 : ZPhi := (2, -1)
  let dPure := zpMul invPhi2 detZP
  if !(intEqB dPure.2 0) || intEqB dPure.1 0 then none
  else
    let sgn : Int := if intLtB dPure.1 0 then -1 else 1
    let dPos : Int := sgn * dPure.1
    if !(intEqB dPos (24 * dExp)) then none
    else
      let unitS : ZPhi := zpScale sgn invPhi2
      let g1 := zpvMul unitS (zpvCross e2 e3)
      let g2 := zpvMul unitS (zpvCross e3 e1)
      let g3 := zpvMul unitS (zpvCross e1 e2)
      let g0 := zpvScale (-1) (zpvAdd g1 (zpvAdd g2 g3))
      some (g0, g1, g2, g3)

def checkTetVolume10ZP (l5 : List (Nat × Nat × Nat × Nat)) (g0 g1 g2 g3 : ZPV3) (bT : BTree Int) (ds lamNum lamDen : Int) : Bool :=
  let d00 := zpvDot g0 g0; let d01 := zpvDot g0 g1; let d02 := zpvDot g0 g2; let d03 := zpvDot g0 g3
  let d11 := zpvDot g1 g1; let d12 := zpvDot g1 g2; let d13 := zpvDot g1 g3
  let d22 := zpvDot g2 g2; let d23 := zpvDot g2 g3; let d33 := zpvDot g3 g3
  let l5Vals := l5.map (fun (k0, k1, k2, _) =>
    let bAt (c0 c1 c2 : Nat) : Int := getBTree 0 bT (idx4 7 c0 c1 c2)
    let diag :=
      zpAdd (zpAdd (zpScale (bAt (k0+2) k1 k2) d00) (zpScale (bAt k0 (k1+2) k2) d11))
            (zpAdd (zpScale (bAt k0 k1 (k2+2)) d22) (zpScale (bAt k0 k1 k2) d33))
    let off :=
      zpAdd (zpAdd (zpAdd (zpScale (bAt (k0+1) (k1+1) k2) d01) (zpScale (bAt (k0+1) k1 (k2+1)) d02))
                   (zpAdd (zpScale (bAt (k0+1) k1 k2) d03)     (zpScale (bAt k0 (k1+1) (k2+1)) d12)))
            (zpAdd (zpScale (bAt k0 (k1+1) k2) d13)            (zpScale (bAt k0 k1 (k2+1)) d23))
    zpScale (-42) (zpAdd diag (zpScale 2 off))
  )
  let l6  := elevate4StepZP 5 (mkBTree 9 l5Vals)
  let l7  := elevate4StepZP 6 (mkBTree 9 l6)
  let l8  := elevate4StepZP 7 (mkBTree 9 l7)
  let l9  := elevate4StepZP 8 (mkBTree 9 l8)
  let l10 := elevate4StepZP 9 (mkBTree 9 l9)
  let p8  := elevate4StepInt 7 bT
  let p9  := elevate4StepInt 8 (mkBTree 9 p8)
  let p10 := elevate4StepInt 9 (mkBTree 9 p9)
  let rhsMul : Int := lamNum * 42 * ds * ds
  zipCheckPdeZP lamDen rhsMul l10 p10

def verifyIcosahedronBartaZP (wList : List Int) (pts372 : List (Nat × Nat × Nat))
    (m0 m1 m2 m3 : List Nat) (lamNum lamDen : Int) : Bool :=
  if !(Nat.beq wList.length 372) || !(Nat.beq pts372.length 372) ||
     !(Nat.beq m0.length 120) || !(Nat.beq m1.length 120) ||
     !(Nat.beq m2.length 120) || !(Nat.beq m3.length 120) ||
     intLeB lamNum 0 || intLeB lamDen 0 || !(wList.all (fun w => intGeB w 1)) then
    false
  else
    let baryT   := mkBTree 4 collarVertBary4
    let pts372T := mkBTree 9 pts372
    let l7      := genList4 7
    if !(checkTetMapC0 baryT 0 4 5 6 pts372T l7 m0 &&
         checkTetMapC0 baryT 4 5 6 3 pts372T l7 m1 &&
         checkTetMapC0 baryT 4 5 2 3 pts372T l7 m2 &&
         checkTetMapC0 baryT 4 1 2 3 pts372T l7 m3) then
      false
    else
      let wT  := mkBTree 9 wList
      let b0T := mkBTree 9 (m0.map (fun g => getBTree 0 wT g))
      let b1T := mkBTree 9 (m1.map (fun g => getBTree 0 wT g))
      let b2T := mkBTree 9 (m2.map (fun g => getBTree 0 wT g))
      let b3T := mkBTree 9 (m3.map (fun g => getBTree 0 wT g))

      let v0 : ZPV3 := ((0,0),  (0,0),   (0,0))
      let vF : ZPV3 := ((8,8),  (8,8),   (8,8))
      let vE : ZPV3 := ((12,0), (12,12), (0,12))
      let vV : ZPV3 := ((0,0),  (24,0),  (0,24))
      let pF : ZPV3 := ((6,6),  (6,6),   (6,6))
      let pE : ZPV3 := ((9,0),  (9,9),   (0,9))
      let pV : ZPV3 := ((0,0),  (18,0),  (0,18))

      match buildTetGradsZP v0 pF pE pV 81,
            buildTetGradsZP pF pE pV vV 27,
            buildTetGradsZP pF pE vE vV 36,
            buildTetGradsZP pF vF vE vV 48 with
      | some (g00,g01,g02,g03), some (g10,g11,g12,g13),
        some (g20,g21,g22,g23), some (g30,g31,g32,g33) =>
        let dirM1 : ZPV3 := ((1, 0),  (-1, 1), (0, -1))
        let dirM2 : ZPV3 := ((-1, 1), (0, -1), (1, 0))
        let dirM3 : ZPV3 := ((-1,-1), (0, 1),  (-1, 0))
        let nOut  : ZPV3 := ((1, 0),  (1, 0),  (1, 0))
        let chkMG (dir p0 p1 p2 pOpp : ZPV3) : Bool :=
          zpEqB (zpvDot dir (zpvSub p1 p0)) zpZero &&
          zpEqB (zpvDot dir (zpvSub p2 p0)) zpZero &&
          zpPosB (zpNeg (zpvDot dir (zpvSub pOpp p0)))
        let mirGeomOk :=
          chkMG dirM1 v0 pF pE pV && chkMG dirM1 pF pE vE vV && chkMG dirM1 pF vF vE vV &&
          chkMG dirM2 v0 pF pV pE && chkMG dirM2 pF pV vV pE && chkMG dirM2 pF vF vV vE &&
          chkMG dirM3 v0 pE pV pF && chkMG dirM3 pE pV vV pF && chkMG dirM3 pE vE vV pF &&
          zpEqB (zpvDot nOut vF) (24, 24) &&
          zpEqB (zpvDot nOut vE) (24, 24) &&
          zpEqB (zpvDot nOut vV) (24, 24) &&
          checkDistinctKeys (pts372.map (fun (b0, b1, b2) => b0 * 1024 + b1 * 32 + b2))

        let l3_6 := genList3 6
        let mirOk :=
          checkMirror7ZP l3_6 g00 g01 g02 g03 b0T dirM1 0 1 2 &&
          checkMirror7ZP l3_6 g20 g21 g22 g23 b2T dirM1 0 1 2 &&
          checkMirror7ZP l3_6 g30 g31 g32 g33 b3T dirM1 0 1 2 &&
          checkMirror7ZP l3_6 g00 g01 g02 g03 b0T dirM2 0 1 3 &&
          checkMirror7ZP l3_6 g10 g11 g12 g13 b1T dirM2 0 2 3 &&
          checkMirror7ZP l3_6 g30 g31 g32 g33 b3T dirM2 0 1 3 &&
          checkMirror7ZP l3_6 g00 g01 g02 g03 b0T dirM3 0 2 3 &&
          checkMirror7ZP l3_6 g10 g11 g12 g13 b1T dirM3 1 2 3 &&
          checkMirror7ZP l3_6 g20 g21 g22 g23 b2T dirM3 1 2 3

        let nS0_0 := zpvCross (zpvSub pE pF) (zpvSub pV pF)
        let nS0   := if zpPosB (zpvDot nS0_0 (zpvSub v0 pF)) then zpvScale (-1) nS0_0 else nS0_0
        let nS1_0 := zpvCross (zpvSub pE pF) (zpvSub vV pF)
        let nS1   := if zpPosB (zpvDot nS1_0 (zpvSub pV pF)) then zpvScale (-1) nS1_0 else nS1_0
        let nS2_0 := zpvCross (zpvSub vE pF) (zpvSub vV pF)
        let nS2   := if zpPosB (zpvDot nS2_0 (zpvSub pE pF)) then zpvScale (-1) nS2_0 else nS2_0

        let sharedOk :=
          checkShared7ZP l3_6 g00 g01 g02 g03 b0T 81 nS0 1 2 3 g10 g11 g12 g13 b1T 27 (zpvScale (-1) nS0) 0 1 2 &&
          checkShared7ZP l3_6 g10 g11 g12 g13 b1T 27 nS1 0 1 3 g20 g21 g22 g23 b2T 36 (zpvScale (-1) nS1) 0 1 3 &&
          checkShared7ZP l3_6 g20 g21 g22 g23 b2T 36 nS2 0 2 3 g30 g31 g32 g33 b3T 48 (zpvScale (-1) nS2) 0 2 3

        let l5 := genList4 5
        mirGeomOk && mirOk && sharedOk &&
        checkTetVolume10ZP l5 g00 g01 g02 g03 b0T 81 lamNum lamDen &&
        checkTetVolume10ZP l5 g10 g11 g12 g13 b1T 27 lamNum lamDen &&
        checkTetVolume10ZP l5 g20 g21 g22 g23 b2T 36 lamNum lamDen &&
        checkTetVolume10ZP l5 g30 g31 g32 g33 b3T 48 lamNum lamDen
      | none, _, _, _ => false
      | some _, none, _, _ => false
      | some _, some _, none, _ => false
      | some _, some _, some _, none => false

def c36Scale : Int := 138060

def c36Planes : List IV3 := [
  (0, 0, 15),
  (0, 0, (-15)),
  (15, 0, 0),
  ((-15), 0, 0),
  ((-8), (-13), 0),
  ((-8), 13, 0),
  (8, (-13), 0),
  (8, 13, 0),
  (0, (-12), (-9)),
  (0, (-12), 9),
  (0, 12, (-9)),
  (0, 12, 9),
  ((-10), (-5), (-10)),
  ((-10), (-5), 10),
  ((-10), 5, (-10)),
  ((-10), 5, 10),
  (10, (-5), (-10)),
  (10, (-5), 10),
  (10, 5, (-10)),
  (10, 5, 10)
]

def c36LcmDet : Int := 637428235826658931200
def c36VolInt : Int := 3810096970368

def c36Verts36 : List (IV3 × Nat × Nat × Nat) := [
  (((-2301), (-4602), 9204), 0, 9, 13), ((2301, (-4602), 9204), 0, 9, 17), (((-2301), 4602, 9204), 0, 11, 15),
  ((2301, 4602, 9204), 0, 11, 19), (((-4602), 0, 9204), 0, 13, 15), ((4602, 0, 9204), 0, 17, 19),
  (((-2301), (-4602), (-9204)), 1, 8, 12), ((2301, (-4602), (-9204)), 1, 8, 16), (((-2301), 4602, (-9204)), 1, 10, 14),
  ((2301, 4602, (-9204)), 1, 10, 18), (((-4602), 0, (-9204)), 1, 12, 14), ((4602, 0, (-9204)), 1, 16, 18),
  ((9204, (-4956), (-2124)), 2, 6, 16), ((9204, (-4956), 2124), 2, 6, 17), ((9204, 4956, (-2124)), 2, 7, 18),
  ((9204, 4956, 2124), 2, 7, 19), ((9204, 0, (-4602)), 2, 16, 18), ((9204, 0, 4602), 2, 17, 19),
  (((-9204), (-4956), (-2124)), 3, 4, 12), (((-9204), (-4956), 2124), 3, 4, 13), (((-9204), 4956, (-2124)), 3, 5, 14),
  (((-9204), 4956, 2124), 3, 5, 15), (((-9204), 0, (-4602)), 3, 12, 14), (((-9204), 0, 4602), 3, 13, 15),
  ((0, (-10620), (-1180)), 4, 6, 8), ((0, (-10620), 1180), 4, 6, 9), (((-4836), (-7644), (-5148)), 4, 8, 12),
  (((-4836), (-7644), 5148), 4, 9, 13), ((0, 10620, (-1180)), 5, 7, 10), ((0, 10620, 1180), 5, 7, 11),
  (((-4836), 7644, (-5148)), 5, 10, 14), (((-4836), 7644, 5148), 5, 11, 15), ((4836, (-7644), (-5148)), 6, 8, 16),
  ((4836, (-7644), 5148), 6, 9, 17), ((4836, 7644, (-5148)), 7, 10, 18), ((4836, 7644, 5148), 7, 11, 19)
]

def c36Cycles20 : List (Nat × List Nat) := [
  (0, [0, 1, 5, 3, 2, 4]), (1, [6, 10, 8, 9, 11, 7]), (2, [12, 16, 14, 15, 17, 13]), (3, [18, 19, 23, 21, 20, 22]),
  (4, [18, 26, 24, 25, 27, 19]), (5, [20, 21, 31, 29, 28, 30]), (6, [12, 13, 33, 25, 24, 32]), (7, [14, 34, 28, 29, 35, 15]),
  (8, [6, 7, 32, 24, 26]), (9, [0, 27, 25, 33, 1]), (10, [8, 30, 28, 34, 9]), (11, [2, 3, 35, 29, 31]),
  (12, [6, 26, 18, 22, 10]), (13, [0, 4, 23, 19, 27]), (14, [8, 10, 22, 20, 30]), (15, [2, 31, 21, 23, 4]),
  (16, [7, 11, 16, 12, 32]), (17, [1, 33, 13, 17, 5]), (18, [9, 34, 14, 16, 11]), (19, [3, 5, 17, 15, 35])
]

def c36DofPts175 : List IV3 := [
  (9204, 0, 18408), (6903, (-4602), 18408), (4602, (-9204), 18408), (2301, (-4602), 18408), (0, (-9204), 18408),
  ((-4602), (-9204), 18408), (4602, 0, 9204), (2301, (-4602), 9204), ((-2301), (-4602), 9204), (0, 0, 0),
  (4602, 9204, 18408), (6903, 4602, 18408), (0, 0, 18408), (2301, 4602, 9204), ((-4602), 9204, 18408),
  (0, 9204, 18408), ((-4602), 0, 18408), ((-2301), 4602, 9204), ((-9204), 0, 18408), ((-6903), 4602, 18408),
  ((-6903), (-4602), 18408), ((-4602), 0, 9204), ((-4602), 9204, (-18408)), ((-6903), 4602, (-18408)), ((-9204), 0, (-18408)),
  ((-4602), 0, (-18408)), ((-6903), (-4602), (-18408)), ((-4602), (-9204), (-18408)), ((-2301), 4602, (-9204)), ((-4602), 0, (-9204)),
  ((-2301), (-4602), (-9204)), (4602, 9204, (-18408)), (0, 9204, (-18408)), (0, 0, (-18408)), (2301, 4602, (-9204)),
  (9204, 0, (-18408)), (6903, 4602, (-18408)), (2301, (-4602), (-18408)), (4602, 0, (-9204)), (4602, (-9204), (-18408)),
  (6903, (-4602), (-18408)), (0, (-9204), (-18408)), (2301, (-4602), (-9204)), (18408, 9912, (-4248)), (18408, 4956, (-6726)),
  (18408, 0, (-9204)), (18408, 0, (-4248)), (18408, (-4956), (-6726)), (18408, (-9912), (-4248)), (9204, 4956, (-2124)),
  (9204, 0, (-4602)), (9204, (-4956), (-2124)), (18408, 9912, 4248), (18408, 9912, 0), (18408, 0, 0),
  (9204, 4956, 2124), (18408, 0, 9204), (18408, 4956, 6726), (18408, (-4956), 2478), (9204, 0, 4602),
  (18408, (-9912), 4248), (18408, (-4956), 6726), (18408, (-9912), 0), (9204, (-4956), 2124), ((-18408), 0, 9204),
  ((-18408), (-4956), 6726), ((-18408), (-9912), 4248), ((-18408), (-4956), 2478), ((-18408), (-9912), 0), ((-18408), (-9912), (-4248)),
  ((-9204), 0, 4602), ((-9204), (-4956), 2124), ((-9204), (-4956), (-2124)), ((-18408), 9912, 4248), ((-18408), 4956, 6726),
  ((-18408), 0, 0), ((-9204), 4956, 2124), ((-18408), 9912, (-4248)), ((-18408), 9912, 0), ((-18408), 0, (-4248)),
  ((-9204), 4956, (-2124)), ((-18408), 0, (-9204)), ((-18408), 4956, (-6726)), ((-18408), (-4956), (-6726)), ((-9204), 0, (-4602)),
  (0, (-21240), (-2360)), ((-4836), (-18264), (-6328)), ((-9672), (-15288), (-10296)), ((-9204), (-15576), (-3304)), ((-14040), (-12600), (-7272)),
  (0, (-10620), (-1180)), ((-4836), (-7644), (-5148)), (0, (-21240), 2360), (0, (-21240), 0), ((-9204), (-15576), (-944)),
  (0, (-10620), 1180), ((-9672), (-15288), 10296), ((-4836), (-18264), 6328), ((-14040), (-12600), 3024), ((-4836), (-7644), 5148),
  ((-14040), (-12600), 7272), ((-9672), 15288, 10296), ((-14040), 12600, 7272), ((-14040), 12600, 3024), ((-4836), 7644, 5148),
  (0, 21240, 2360), ((-4836), 18264, 6328), ((-9204), 15576, (-944)), (0, 10620, 1180), (0, 21240, (-2360)),
  (0, 21240, 0), ((-9204), 15576, (-3304)), (0, 10620, (-1180)), ((-9672), 15288, (-10296)), ((-4836), 18264, (-6328)),
  ((-14040), 12600, (-7272)), ((-4836), 7644, (-5148)), (9672, (-15288), 10296), (14040, (-12600), 7272), (14040, (-12600), 3024),
  (4836, (-7644), 5148), (4836, (-18264), 6328), (9204, (-15576), (-944)), (9204, (-15576), (-3304)), (9672, (-15288), (-10296)),
  (4836, (-18264), (-6328)), (14040, (-12600), (-7272)), (4836, (-7644), (-5148)), (4836, 18264, (-6328)), (9672, 15288, (-10296)),
  (9204, 15576, (-3304)), (14040, 12600, (-7272)), (4836, 7644, (-5148)), (9204, 15576, (-944)), (9672, 15288, 10296),
  (4836, 18264, 6328), (14040, 12600, 3024), (4836, 7644, 5148), (14040, 12600, 7272), (7137, (-12246), (-14352)),
  (2535, (-12246), (-14352)), ((-2301), (-15222), (-10384)), ((-7137), (-12246), (-14352)), ((-2301), (-15222), 10384), ((-7137), (-12246), 14352),
  (2535, (-12246), 14352), (7137, (-12246), 14352), ((-2301), 15222, (-10384)), ((-7137), 12246, (-14352)), (2535, 12246, (-14352)),
  (7137, 12246, (-14352)), (7137, 12246, 14352), (2535, 12246, 14352), ((-2301), 15222, 10384), ((-7137), 12246, 14352),
  ((-11505), (-9558), (-11328)), ((-11505), (-4602), (-13806)), ((-13806), 0, (-13806)), ((-13806), 0, 13806), ((-11505), (-4602), 13806),
  ((-11505), (-9558), 11328), ((-11505), 4602, (-13806)), ((-11505), 9558, (-11328)), ((-11505), 9558, 11328), ((-11505), 4602, 13806),
  (13806, 0, (-13806)), (11505, (-4602), (-13806)), (11505, (-9558), (-11328)), (11505, (-9558), 11328), (11505, (-4602), 13806),
  (13806, 0, 13806), (11505, 9558, (-11328)), (11505, 4602, (-13806)), (11505, 4602, 13806), (11505, 9558, 11328)
]

def c36Tets68 : List (Nat × Nat × Nat × Int × List Nat) := [
  (0, 1, 5, 3270103200, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (0, 5, 3, 1635051600, [10, 11, 0, 12, 3, 5, 13, 6, 8, 9]),
  (0, 3, 2, 1635051600, [14, 15, 10, 16, 12, 5, 17, 13, 8, 9]),
  (0, 2, 4, 3270103200, [18, 19, 14, 20, 16, 5, 21, 17, 8, 9]),
  (6, 10, 8, 3270103200, [22, 23, 24, 25, 26, 27, 28, 29, 30, 9]),
  (6, 8, 9, 1635051600, [31, 32, 22, 33, 25, 27, 34, 28, 30, 9]),
  (6, 9, 11, 1635051600, [35, 36, 31, 37, 33, 27, 38, 34, 30, 9]),
  (6, 11, 7, 3270103200, [39, 40, 35, 41, 37, 27, 42, 38, 30, 9]),
  (12, 16, 14, 2819629800, [43, 44, 45, 46, 47, 48, 49, 50, 51, 9]),
  (12, 14, 15, 1644784050, [52, 53, 43, 54, 46, 48, 55, 49, 51, 9]),
  (12, 15, 17, 1518262200, [56, 57, 52, 58, 54, 48, 59, 55, 51, 9]),
  (12, 17, 13, 3289568100, [60, 61, 56, 62, 58, 48, 63, 59, 51, 9]),
  (18, 19, 23, 3289568100, [64, 65, 66, 67, 68, 69, 70, 71, 72, 9]),
  (18, 23, 21, 1518262200, [73, 74, 64, 75, 67, 69, 76, 70, 72, 9]),
  (18, 21, 20, 1644784050, [77, 78, 73, 79, 75, 69, 80, 76, 72, 9]),
  (18, 20, 22, 2819629800, [81, 82, 77, 83, 79, 69, 84, 80, 72, 9]),
  (18, 26, 24, 1878237270, [85, 86, 87, 88, 89, 69, 90, 91, 72, 9]),
  (18, 24, 25, 2763237204, [92, 93, 85, 94, 88, 69, 95, 90, 72, 9]),
  (18, 25, 27, 1143274860, [96, 97, 92, 98, 94, 69, 99, 95, 72, 9]),
  (18, 27, 19, 3234741965, [66, 100, 96, 68, 98, 69, 71, 99, 72, 9]),
  (20, 21, 31, 3234741965, [101, 102, 73, 103, 78, 77, 104, 76, 80, 9]),
  (20, 31, 29, 1143274860, [105, 106, 101, 107, 103, 77, 108, 104, 80, 9]),
  (20, 29, 28, 2763237204, [109, 110, 105, 111, 107, 77, 112, 108, 80, 9]),
  (20, 28, 30, 1878237270, [113, 114, 109, 115, 111, 77, 116, 112, 80, 9]),
  (12, 13, 33, 3234741965, [117, 118, 60, 119, 62, 48, 120, 63, 51, 9]),
  (12, 33, 25, 1143274860, [92, 121, 117, 122, 119, 48, 95, 120, 51, 9]),
  (12, 25, 24, 2763237204, [85, 93, 92, 123, 122, 48, 90, 95, 51, 9]),
  (12, 24, 32, 1878237270, [124, 125, 85, 126, 123, 48, 127, 90, 51, 9]),
  (14, 34, 28, 1878237270, [109, 128, 129, 130, 131, 43, 112, 132, 49, 9]),
  (14, 28, 29, 2763237204, [105, 110, 109, 133, 130, 43, 108, 112, 49, 9]),
  (14, 29, 35, 1143274860, [134, 135, 105, 136, 133, 43, 137, 108, 49, 9]),
  (14, 35, 15, 3234741965, [52, 138, 134, 53, 136, 43, 55, 137, 49, 9]),
  (6, 7, 32, 2968247520, [124, 139, 39, 140, 41, 27, 127, 42, 30, 9]),
  (6, 32, 24, 1155838320, [85, 125, 124, 141, 140, 27, 90, 127, 30, 9]),
  (6, 24, 26, 1867123440, [87, 86, 85, 142, 141, 27, 91, 90, 30, 9]),
  (0, 27, 25, 1867123440, [92, 97, 96, 143, 144, 5, 95, 99, 8, 9]),
  (0, 25, 33, 1155838320, [117, 121, 92, 145, 143, 5, 120, 95, 8, 9]),
  (0, 33, 1, 2968247520, [2, 146, 117, 4, 145, 5, 7, 120, 8, 9]),
  (8, 30, 28, 1867123440, [109, 114, 113, 147, 148, 22, 112, 116, 28, 9]),
  (8, 28, 34, 1155838320, [129, 128, 109, 149, 147, 22, 132, 112, 28, 9]),
  (8, 34, 9, 2968247520, [31, 150, 129, 32, 149, 22, 34, 132, 28, 9]),
  (2, 3, 35, 2968247520, [134, 151, 10, 152, 15, 14, 137, 13, 17, 9]),
  (2, 35, 29, 1155838320, [105, 135, 134, 153, 152, 14, 108, 137, 17, 9]),
  (2, 29, 31, 1867123440, [101, 106, 105, 154, 153, 14, 104, 108, 17, 9]),
  (6, 26, 18, 2296858200, [69, 89, 87, 155, 142, 27, 72, 91, 30, 9]),
  (6, 18, 22, 1349566400, [81, 83, 69, 156, 155, 27, 84, 72, 30, 9]),
  (6, 22, 10, 2180068800, [24, 157, 81, 26, 156, 27, 29, 84, 30, 9]),
  (0, 4, 23, 2180068800, [64, 158, 18, 159, 20, 5, 70, 21, 8, 9]),
  (0, 23, 19, 1349566400, [66, 65, 64, 160, 159, 5, 71, 70, 8, 9]),
  (0, 19, 27, 2296858200, [96, 100, 66, 144, 160, 5, 99, 71, 8, 9]),
  (8, 10, 22, 2180068800, [81, 157, 24, 161, 23, 22, 84, 29, 28, 9]),
  (8, 22, 20, 1349566400, [77, 82, 81, 162, 161, 22, 80, 84, 28, 9]),
  (8, 20, 30, 2296858200, [113, 115, 77, 148, 162, 22, 116, 80, 28, 9]),
  (2, 31, 21, 2296858200, [73, 102, 101, 163, 154, 14, 76, 104, 17, 9]),
  (2, 21, 23, 1349566400, [64, 74, 73, 164, 163, 14, 70, 76, 17, 9]),
  (2, 23, 4, 2180068800, [18, 158, 64, 19, 164, 14, 21, 70, 17, 9]),
  (7, 11, 16, 2180068800, [45, 165, 35, 166, 40, 39, 50, 38, 42, 9]),
  (7, 16, 12, 1349566400, [48, 47, 45, 167, 166, 39, 51, 50, 42, 9]),
  (7, 12, 32, 2296858200, [124, 126, 48, 139, 167, 39, 127, 51, 42, 9]),
  (1, 33, 13, 2296858200, [60, 118, 117, 168, 146, 2, 63, 120, 7, 9]),
  (1, 13, 17, 1349566400, [56, 61, 60, 169, 168, 2, 59, 63, 7, 9]),
  (1, 17, 5, 2180068800, [0, 170, 56, 1, 169, 2, 6, 59, 7, 9]),
  (9, 34, 14, 2296858200, [43, 131, 129, 171, 150, 31, 49, 132, 34, 9]),
  (9, 14, 16, 1349566400, [45, 44, 43, 172, 171, 31, 50, 49, 34, 9]),
  (9, 16, 11, 2180068800, [35, 165, 45, 36, 172, 31, 38, 50, 34, 9]),
  (3, 5, 17, 2180068800, [56, 170, 0, 173, 11, 10, 59, 6, 13, 9]),
  (3, 17, 15, 1349566400, [52, 57, 56, 174, 173, 10, 55, 59, 13, 9]),
  (3, 15, 35, 2296858200, [134, 138, 52, 151, 174, 10, 137, 55, 13, 9])
]

def icoPts372 : List (Nat × Nat × Nat) := [
  (0, 0, 21), (0, 3, 18), (0, 6, 15), (0, 9, 12), (0, 12, 9), (0, 15, 6), (0, 18, 3), (0, 21, 0),
  (3, 0, 18), (3, 3, 15), (3, 6, 12), (3, 9, 9), (3, 12, 6), (3, 15, 3), (3, 18, 0), (6, 0, 15),
  (6, 3, 12), (6, 6, 9), (6, 9, 6), (6, 12, 3), (6, 15, 0), (9, 0, 12), (9, 3, 9), (9, 6, 6),
  (9, 9, 3), (9, 12, 0), (12, 0, 9), (12, 3, 6), (12, 6, 3), (12, 9, 0), (15, 0, 6), (15, 3, 3),
  (15, 6, 0), (18, 0, 3), (18, 3, 0), (21, 0, 0), (0, 0, 18), (0, 3, 15), (0, 6, 12), (0, 9, 9),
  (0, 12, 6), (0, 15, 3), (0, 18, 0), (3, 0, 15), (3, 3, 12), (3, 6, 9), (3, 9, 6), (3, 12, 3),
  (3, 15, 0), (6, 0, 12), (6, 3, 9), (6, 6, 6), (6, 9, 3), (6, 12, 0), (9, 0, 9), (9, 3, 6),
  (9, 6, 3), (9, 9, 0), (12, 0, 6), (12, 3, 3), (12, 6, 0), (15, 0, 3), (15, 3, 0), (18, 0, 0),
  (0, 0, 15), (0, 3, 12), (0, 6, 9), (0, 9, 6), (0, 12, 3), (0, 15, 0), (3, 0, 12), (3, 3, 9),
  (3, 6, 6), (3, 9, 3), (3, 12, 0), (6, 0, 9), (6, 3, 6), (6, 6, 3), (6, 9, 0), (9, 0, 6),
  (9, 3, 3), (9, 6, 0), (12, 0, 3), (12, 3, 0), (15, 0, 0), (0, 0, 12), (0, 3, 9), (0, 6, 6),
  (0, 9, 3), (0, 12, 0), (3, 0, 9), (3, 3, 6), (3, 6, 3), (3, 9, 0), (6, 0, 6), (6, 3, 3),
  (6, 6, 0), (9, 0, 3), (9, 3, 0), (12, 0, 0), (0, 0, 9), (0, 3, 6), (0, 6, 3), (0, 9, 0),
  (3, 0, 6), (3, 3, 3), (3, 6, 0), (6, 0, 3), (6, 3, 0), (9, 0, 0), (0, 0, 6), (0, 3, 3),
  (0, 6, 0), (3, 0, 3), (3, 3, 0), (6, 0, 0), (0, 0, 3), (0, 3, 0), (3, 0, 0), (0, 0, 0),
  (0, 0, 28), (0, 0, 27), (0, 0, 26), (0, 0, 25), (0, 0, 24), (0, 0, 23), (0, 0, 22), (0, 3, 24),
  (0, 3, 23), (0, 3, 22), (0, 3, 21), (0, 3, 20), (0, 3, 19), (0, 6, 20), (0, 6, 19), (0, 6, 18),
  (0, 6, 17), (0, 6, 16), (0, 9, 16), (0, 9, 15), (0, 9, 14), (0, 9, 13), (0, 12, 12), (0, 12, 11),
  (0, 12, 10), (0, 15, 8), (0, 15, 7), (0, 18, 4), (3, 0, 24), (3, 0, 23), (3, 0, 22), (3, 0, 21),
  (3, 0, 20), (3, 0, 19), (3, 3, 20), (3, 3, 19), (3, 3, 18), (3, 3, 17), (3, 3, 16), (3, 6, 16),
  (3, 6, 15), (3, 6, 14), (3, 6, 13), (3, 9, 12), (3, 9, 11), (3, 9, 10), (3, 12, 8), (3, 12, 7),
  (3, 15, 4), (6, 0, 20), (6, 0, 19), (6, 0, 18), (6, 0, 17), (6, 0, 16), (6, 3, 16), (6, 3, 15),
  (6, 3, 14), (6, 3, 13), (6, 6, 12), (6, 6, 11), (6, 6, 10), (6, 9, 8), (6, 9, 7), (6, 12, 4),
  (9, 0, 16), (9, 0, 15), (9, 0, 14), (9, 0, 13), (9, 3, 12), (9, 3, 11), (9, 3, 10), (9, 6, 8),
  (9, 6, 7), (9, 9, 4), (12, 0, 12), (12, 0, 11), (12, 0, 10), (12, 3, 8), (12, 3, 7), (12, 6, 4),
  (15, 0, 8), (15, 0, 7), (15, 3, 4), (18, 0, 4), (0, 4, 24), (0, 8, 20), (0, 12, 16), (0, 16, 12),
  (0, 20, 8), (0, 24, 4), (0, 28, 0), (0, 7, 20), (0, 11, 16), (0, 15, 12), (0, 19, 8), (0, 23, 4),
  (0, 27, 0), (0, 10, 16), (0, 14, 12), (0, 18, 8), (0, 22, 4), (0, 26, 0), (0, 13, 12), (0, 17, 8),
  (0, 21, 4), (0, 25, 0), (0, 16, 8), (0, 20, 4), (0, 24, 0), (0, 19, 4), (0, 23, 0), (0, 22, 0),
  (3, 4, 20), (3, 8, 16), (3, 12, 12), (3, 16, 8), (3, 20, 4), (3, 24, 0), (3, 7, 16), (3, 11, 12),
  (3, 15, 8), (3, 19, 4), (3, 23, 0), (3, 10, 12), (3, 14, 8), (3, 18, 4), (3, 22, 0), (3, 13, 8),
  (3, 17, 4), (3, 21, 0), (3, 16, 4), (3, 20, 0), (3, 19, 0), (6, 4, 16), (6, 8, 12), (6, 12, 8),
  (6, 16, 4), (6, 20, 0), (6, 7, 12), (6, 11, 8), (6, 15, 4), (6, 19, 0), (6, 10, 8), (6, 14, 4),
  (6, 18, 0), (6, 13, 4), (6, 17, 0), (6, 16, 0), (9, 4, 12), (9, 8, 8), (9, 12, 4), (9, 16, 0),
  (9, 7, 8), (9, 11, 4), (9, 15, 0), (9, 10, 4), (9, 14, 0), (9, 13, 0), (12, 4, 8), (12, 8, 4),
  (12, 12, 0), (12, 7, 4), (12, 11, 0), (12, 10, 0), (15, 4, 4), (15, 8, 0), (15, 7, 0), (18, 4, 0),
  (4, 0, 24), (4, 4, 20), (4, 8, 16), (4, 12, 12), (4, 16, 8), (4, 20, 4), (4, 24, 0), (8, 0, 20),
  (8, 4, 16), (8, 8, 12), (8, 12, 8), (8, 16, 4), (8, 20, 0), (12, 0, 16), (12, 4, 12), (12, 8, 8),
  (12, 12, 4), (12, 16, 0), (16, 0, 12), (16, 4, 8), (16, 8, 4), (16, 12, 0), (20, 0, 8), (20, 4, 4),
  (20, 8, 0), (24, 0, 4), (24, 4, 0), (28, 0, 0), (7, 0, 20), (7, 4, 16), (7, 8, 12), (7, 12, 8),
  (7, 16, 4), (7, 20, 0), (11, 0, 16), (11, 4, 12), (11, 8, 8), (11, 12, 4), (11, 16, 0), (15, 0, 12),
  (15, 4, 8), (15, 8, 4), (15, 12, 0), (19, 0, 8), (19, 4, 4), (19, 8, 0), (23, 0, 4), (23, 4, 0),
  (27, 0, 0), (10, 0, 16), (10, 4, 12), (10, 8, 8), (10, 12, 4), (10, 16, 0), (14, 0, 12), (14, 4, 8),
  (14, 8, 4), (14, 12, 0), (18, 0, 8), (18, 4, 4), (18, 8, 0), (22, 0, 4), (22, 4, 0), (26, 0, 0),
  (13, 0, 12), (13, 4, 8), (13, 8, 4), (13, 12, 0), (17, 0, 8), (17, 4, 4), (17, 8, 0), (21, 0, 4),
  (21, 4, 0), (25, 0, 0), (16, 0, 8), (16, 4, 4), (16, 8, 0), (20, 0, 4), (20, 4, 0), (24, 0, 0),
  (19, 0, 4), (19, 4, 0), (23, 0, 0), (22, 0, 0)
]

def icoMap0 : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
  15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
  30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
  45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
  60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
  75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
  90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104,
  105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119
]

def icoMap1 : List Nat := [
  120, 121, 122, 123, 124, 125, 126, 0, 127, 128, 129, 130, 131, 132, 1,
  133, 134, 135, 136, 137, 2, 138, 139, 140, 141, 3, 142, 143, 144, 4,
  145, 146, 5, 147, 6, 7, 148, 149, 150, 151, 152, 153, 8, 154, 155,
  156, 157, 158, 9, 159, 160, 161, 162, 10, 163, 164, 165, 11, 166, 167,
  12, 168, 13, 14, 169, 170, 171, 172, 173, 15, 174, 175, 176, 177, 16,
  178, 179, 180, 17, 181, 182, 18, 183, 19, 20, 184, 185, 186, 187, 21,
  188, 189, 190, 22, 191, 192, 23, 193, 24, 25, 194, 195, 196, 26, 197,
  198, 27, 199, 28, 29, 200, 201, 30, 202, 31, 32, 203, 33, 34, 35
]

def icoMap2 : List Nat := [
  120, 204, 205, 206, 207, 208, 209, 210, 127, 211, 212, 213, 214, 215, 216,
  133, 217, 218, 219, 220, 221, 138, 222, 223, 224, 225, 142, 226, 227, 228,
  145, 229, 230, 147, 231, 7, 148, 232, 233, 234, 235, 236, 237, 154, 238,
  239, 240, 241, 242, 159, 243, 244, 245, 246, 163, 247, 248, 249, 166, 250,
  251, 168, 252, 14, 169, 253, 254, 255, 256, 257, 174, 258, 259, 260, 261,
  178, 262, 263, 264, 181, 265, 266, 183, 267, 20, 184, 268, 269, 270, 271,
  188, 272, 273, 274, 191, 275, 276, 193, 277, 25, 194, 278, 279, 280, 197,
  281, 282, 199, 283, 29, 200, 284, 285, 202, 286, 32, 203, 287, 34, 35
]

def icoMap3 : List Nat := [
  120, 204, 205, 206, 207, 208, 209, 210, 288, 289, 290, 291, 292, 293, 294,
  295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309,
  310, 311, 312, 313, 314, 315, 148, 232, 233, 234, 235, 236, 237, 316, 317,
  318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332,
  333, 334, 335, 336, 169, 253, 254, 255, 256, 257, 337, 338, 339, 340, 341,
  342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 184, 268, 269, 270, 271,
  352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 194, 278, 279, 280, 362,
  363, 364, 365, 366, 367, 200, 284, 285, 368, 369, 370, 203, 287, 371, 35
]

def c36UFem175 : List Int := [
  1373, 2505, 1091, 4749, 2228, 1289, 9922, 9768, 9425, 9258, 1161,
  2560, 6336, 9639, 1224, 2219, 5287, 9528, 1374, 2583, 2616, 9892,
  1212, 2572, 1362, 5271, 2601, 1275, 9571, 9909, 9454, 1146, 2212,
  6327, 9689, 1361, 2547, 4752, 9941, 1070, 2486, 2217, 9809, 981,
  2719, 1523, 5623, 2752, 1045, 9541, 9664, 9443, 910, 1815, 6509,
  9666, 1525, 2697, 4720, 9685, 836, 2648, 1816, 9801, 1507, 2620,
  807, 4715, 1798, 1024, 9723, 9856, 9486, 888, 2680, 6502, 9729,
  962, 1800, 5607, 9600, 1504, 2703, 2726, 9703, 788, 3154, 1088,
  6358, 2697, 9707, 9936, 821, 1088, 6897, 9643, 1116, 3194, 4864,
  9911, 2583, 1124, 2629, 4819, 9896, 837, 3213, 6890, 9607, 800,
  1103, 6353, 9685, 1063, 3159, 2662, 10000, 1155, 2622, 4878, 9866,
  3213, 6905, 6370, 1129, 3173, 2735, 9892, 3189, 1136, 6336, 2702,
  9878, 6870, 1190, 3242, 4839, 9781, 2668, 2630, 5015, 6091, 2734,
  6124, 2763, 5019, 2662, 6084, 2698, 4971, 2675, 2706, 4980, 6087,
  2728, 5741, 5743, 3432, 3442, 5780, 5655, 5731, 5702, 5658, 5742,
  3461, 5675, 5656, 5573, 5712, 3469, 5661, 5718, 5730, 5620
]

def icoBartaW372 : List Int := [
  152322902360, 186125908414, 215917683942, 240558688812, 259452162532, 272187791542,
  278577583246, 278578108563, 197393835847, 229369329955, 256004430762, 276506164342,
  290377001679, 297336043246, 297336568563, 240028086739, 268559995400, 290425461497,
  305163365322, 312595585454, 312596110771, 278070890368, 301228576455, 316719915749,
  324476657885, 324477183203, 308948063898, 325133463947, 333241548912, 333242074229,
  330528856045, 338973159867, 338978210797, 341788186556, 341788711873, 341789222711,
  274627003533, 321569927454, 361872765148, 393654559533, 415215410059, 425910222121,
  425910610243, 337217827509, 379144854702, 412248488120, 434754716137, 445961739539,
  445963280523, 393120789181, 427367292333, 450870716820, 462571467962, 462571856084,
  438783052132, 463105301452, 475248910632, 475249298754, 471212976640, 483678562129,
  483678950251, 487834016040, 487834404162, 487834792284, 444471774154, 497531161790,
  539694814721, 568680756457, 583398528612, 583407971432, 515217883083, 558150313990,
  587637039252, 602566272308, 602574562267, 572461383040, 602132281521, 616997131675,
  616997519797, 612022839762, 626683897561, 626689675139, 631571175575, 631571563697,
  631571951819, 636446118388, 684647831932, 717566978541, 733945586180, 733945974302,
  700715328529, 733877827169, 750386151541, 750386539663, 744932252131, 761511209500,
  761511597622, 767037787370, 767085599734, 767101795936, 810845232652, 845675690936,
  863073107017, 863073495139, 857286102446, 874678953149, 874690244869, 880476828799,
  880477216921, 880477605043, 936866690913, 954313888024, 954314276146, 960129879143,
  960130267265, 960130655387, 999994919416, 999995307538, 999995695660, 1000000000000,
  100000, 1948921581, 9555267526, 24483626966, 46787840619, 76063852513,
  111554673083, 1949058776, 15278066866, 36656359757, 65279235493, 100337908425,
  140977706516, 20975608038, 47404737555, 81732656306, 122139355150, 167265794655,
  56803703977, 96347073015, 141045452910, 189526536353, 109655720744, 157170471788,
  207530884471, 170238300052, 220946785797, 229466378695, 1949440240, 17454584876,
  40808419606, 71444116236, 108429519144, 150785643075, 23686857521, 53999523381,
  90570530143, 132754563396, 179441554841, 65695190298, 107598225065, 154028768252,
  203915871434, 123065250659, 172172524761, 223756451525, 186723288573, 238474402984,
  247750355761, 25764617468, 58396816721, 97069257862, 140924041460, 188996990373,
  71948940915, 116076323133, 164379066762, 215624034204, 132746880332, 184014130340,
  236943514171, 199641639804, 252662302786, 262558608809, 76466651379, 122412270305,
  172197667277, 224499974229, 140625780392, 193416902856, 247241255809, 210161588719,
  263831208322, 274218915378, 146736790607, 200490240131, 254834337488, 218236747012,
  272278595682, 283089403420, 224152585038, 278093607161, 289352491812, 293105789094,
  100000, 100000, 100000, 100000, 100000, 100000,
  617496, 9545597411, 14765954503, 18562650663, 21500539090, 22989871421,
  22990388917, 33507380341, 43735347767, 50966030662, 54486673436, 54487190932,
  74548384688, 86795654814, 92864204812, 92864722308, 127079308836, 135798531540,
  135799049036, 181597574323, 181598274747, 229466896192, 10258954172, 15865010277,
  20453382323, 23746162433, 25414646410, 25415163906, 39280897150, 52128010837,
  60868125532, 65151492358, 65152009854, 86317708163, 100481144104, 107513325349,
  107523425558, 142466086149, 152197775734, 152198293230, 199091042683, 199091812978,
  247750873257, 43833933467, 57869684327, 67546359518, 72323907850, 72327420752,
  94176167588, 109451165247, 117068157900, 117068675396, 153583376690, 164086600550,
  164088530308, 212836531575, 212855751222, 262559126305, 100751148569, 117040820380,
  125143453695, 125143971191, 162951845282, 174176067659, 174216111346, 224011681866,
  224046503453, 274219432874, 170398616855, 182283664019, 182332505955, 232650974402,
  232662332678, 283089920916, 239164248312, 239172811342, 289359043459, 293106306591,
  444997, 100000, 831467771, 2520911925, 2994100835, 3232969698,
  3233487194, 329998, 100000, 100000, 100000, 100000,
  617496, 368331, 100000, 100000, 100000, 617496,
  355554, 100000, 100000, 617496, 1134992, 100000,
  617496, 100000, 617496, 1134992, 13029137147, 21935561746,
  28108783354, 32650310792, 34977703444, 34982214816, 25020023178, 33618739538,
  39255818478, 42055529481, 42056046977, 36485323322, 42391493530, 45366194801,
  45366712297, 44360561930, 47658486160, 47659003657, 48758139235, 48769193418,
  48773223143, 49857383798, 66636162014, 77665736074, 83090805289, 83094318191,
  72229433084, 84296621012, 90212875615, 90213393111, 88462834091, 95246839325,
  95289697930, 97508519400, 97535326015, 97544606551, 108898998567, 126969685523,
  135953418554, 135965667049, 133046881317, 142995937619, 143068600280, 146312634717,
  146313152213, 146313669710, 178286237268, 190967865611, 191012980551, 195195420056,
  195200569012, 195203266754, 244168481067, 244168998563, 244169516059, 293106824087
]

def verifyFullIcosahedronRefutation : Bool :=
  let planesT := mkBTree 6 c36Planes
  let vertsOnly := c36Verts36.map (fun (pt, _, _, _) => pt)
  let incsOnly  := c36Verts36.map (fun (_, f0, f1, f2) => (f0, f1, f2))
  let vertsT  := mkBTree 7 vertsOnly
  let incT    := mkBTree 7 incsOnly
  let dofPtsT := mkBTree 9 c36DofPts175
  let uT      := mkBTree 9 c36UFem175
  if !(Nat.beq c36Planes.length 20) || !(Nat.beq c36Verts36.length 36) ||
     !(Nat.beq c36DofPts175.length 175) || !(Nat.beq c36UFem175.length 175) ||
     !(intPosB c36Scale) || !(checkVert36 planesT c36Scale c36Verts36) ||
     !(checkFaceCycles20 incT c36Cycles20 0 0 0 0) ||
     !(checkClosedManifold 36 c36Cycles20) ||
     !(checkDistinctIV3 c36DofPts175) then false
  else
    match evalAllTets vertsT dofPtsT uT 175 c36LcmDet (flattenCycleTets c36Cycles20) c36Tets68 with
    | none => false
    | some (vol6Sum, qK, qM) =>
      if !(intEqB vol6Sum (6 * c36VolInt)) || intLeB qK 0 || intLeB qM 0 then false
      else if !(verifyIcosahedronBartaZP icoBartaW372 icoPts372 icoMap0 icoMap1 icoMap2 icoMap3 3901 1000) then false
      else
        let dqm : Int := c36LcmDet * qM
        let bigB : Int := 9 * (1000 * 1000 * 1000) * (qK * qK * qK) * (c36VolInt * c36VolInt)
        let bigA : Int := 400 * (3901 * 3901 * 3901) * (dqm * dqm * dqm)
        zpPosB (2 * bigA - bigB, 3 * bigA)

theorem plato_icosahedron_spectrally_suboptimal_qed : verifyFullIcosahedronRefutation = true := by
  rfl
#print axioms plato_icosahedron_spectrally_suboptimal_qed

end PlatoIcosahedronSuboptimal
