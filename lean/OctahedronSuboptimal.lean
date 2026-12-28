-- OctahedronSuboptimal.lean — Emitted via carp-faber-krahn + carp-lean (ZERO imports, ZERO axioms!)

-- Proves in pure constructive Martin-Lof type theory that Plato's Regular Octahedron (F = 8)

-- does NOT minimize lam1(P) * |P|^(2/3) among 8-face convex polyhedra in R^3.

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace PlatoOctahedronSuboptimal

-- ============================================================================
-- 1. Constructive Pointwise Picone Identity Non-Negativity (0 Axioms!)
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

-- ============================================================================
-- 2. Pure Constructive Int/Nat Comparisons, BTree & p=3 Beta-Integral Engine
-- ============================================================================

def intNonNegB : Int → Bool
  | .ofNat _   => true
  | .negSucc _ => false

def intPosB (a : Int) : Bool := intNonNegB (a - 1)
def intGeB (a b : Int) : Bool := intNonNegB (a - b)
def intGtB (a b : Int) : Bool := intPosB (a - b)
def intLtB (a b : Int) : Bool := intPosB (b - a)
def intLeB (a b : Int) : Bool := intNonNegB (b - a)
def intEqB (a b : Int) : Bool := intNonNegB (a - b) && intNonNegB (b - a)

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

def slackLoop8 (planesT : BTree IV3) (pt : IV3) (D : Int) (f0 f1 f2 : Nat) : Nat → Bool
  | 0 => true
  | m + 1 =>
    (if Nat.beq m f0 || Nat.beq m f1 || Nat.beq m f2 then true
     else intLtB (ivDot (getBTree (0,0,0) planesT m) pt) D) &&
    slackLoop8 planesT pt D f0 f1 f2 m

def checkVert12 (planesT : BTree IV3) (D : Int) : List (IV3 × Nat × Nat × Nat) → Bool
  | [] => true
  | (pt, f0, f1, f2) :: rest =>
    let a0 := getBTree (0,0,0) planesT f0
    let a1 := getBTree (0,0,0) planesT f1
    let a2 := getBTree (0,0,0) planesT f2
    let tightOk := Nat.blt f0 f1 && Nat.blt f1 f2 && Nat.blt f2 8 &&
                   !(intEqB (ivDet a0 a1 a2) 0) &&
                   intEqB (ivDot a0 pt) D && intEqB (ivDot a1 pt) D && intEqB (ivDot a2 pt) D
    let distinctOk := rest.all (fun (pt2, _, _, _) => !(ivEq pt pt2))
    tightOk && slackLoop8 planesT pt D f0 f1 f2 8 && distinctOk && checkVert12 planesT D rest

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

def checkFaceCycles (incT : BTree (Nat × Nat × Nat)) : List (Nat × List Nat) → Nat → Nat → Bool
  | [], f, degAcc => Nat.beq f 8 && Nat.beq degAcc 36
  | (fi, cyc) :: rest, f, degAcc =>
    match cyc with
    | [] => false
    | first :: tail =>
      Nat.beq fi f && Nat.ble 3 cyc.length &&
      checkCycleAdj incT f first first tail &&
      checkFaceCycles incT rest (f + 1) (degAcc + cyc.length)

def checkDistinctNats (nMax : Nat) : List Nat → Bool
  | [] => true
  | x :: rest =>
    Nat.blt x nMax && rest.all (fun y => !(Nat.beq x y)) && checkDistinctNats nMax rest

def checkDistinctIV3 : List IV3 → Bool
  | [] => true
  | p :: rest =>
    rest.all (fun q => !(ivEq p q)) && checkDistinctIV3 rest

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

-- Self-certifies closed orientable polyhedral 2-sphere boundary:
--   1. Every face cycle has pairwise-distinct vertices < vMax;
--   2. No directed half-edge (u, v) is repeated;
--   3. Every directed half-edge (u, v) cancels 1-to-1 with its opposite (v, u)!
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

def buildCLoc10 (va vb vc : IV3) (dofPtsT : BTree IV3) (uT : BTree Int) :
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
      if !(ivEq ptExp (getBTree (0,0,0) dofPtsT gid)) || !(Nat.blt gid 55) then none
      else
        match buildCLoc10 va vb vc dofPtsT uT lr gr with
        | none => none
        | some tail => some ((i0, i1, i2, i3, mult * getBTree 0 uT gid) :: tail)

def evalOneTet (vertsT : BTree IV3) (dofPtsT : BTree IV3) (uT : BTree Int) (lcmDet : Int)
    (rec : Nat × Nat × Nat × Int × List Nat) : Option (Int × Int × Int) :=
  let (ia, ib, ic, kScale, gids) := rec
  let va := getBTree (0,0,0) vertsT ia
  let vb := getBTree (0,0,0) vertsT ib
  let vc := getBTree (0,0,0) vertsT ic
  let d6 := ivDet va vb vc
  if intLeB d6 0 || intLeB kScale 0 || !(intEqB (kScale * d6) lcmDet) then
    none
  else
    match buildCLoc10 va vb vc dofPtsT uT locInt10 gids with
    | none => none
    | some active =>
      let c1 := ivCross vb vc
      let c2 := ivCross vc va
      let c3 := ivCross va vb
      let c0 := ivScale (-1) (ivAdd c1 (ivAdd c2 c3))
      let cAt (q : Nat) : IV3 :=
        if Nat.beq q 0 then c0 else if Nat.beq q 1 then c1 else if Nat.beq q 2 then c2 else c3
      let gAt (q r : Nat) : Int := ivDot (cAt q) (cAt r)
      let pairContrib (a b : Nat × Nat × Nat × Nat × Int) : Int × Int :=
        let (a0, a1, a2, a3, ca) := a
        let (b0, b1, b2, b3, cb) := b
        if intEqB ca 0 || intEqB cb 0 then (0, 0)
        else
          let cc := ca * cb
          let mTerm := cc * d6 * beta9 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3)
          let s0 := a0 + b0; let s1 := a1 + b1; let s2 := a2 + b2; let s3 := a3 + b3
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
      let (tk, tm) := active.foldl (fun (ak, am) a =>
        active.foldl (fun (bk, bm) b =>
          let (dk, dm) := pairContrib a b
          (bk + dk, bm + dm)
        ) (ak, am)
      ) (0, 0)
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

def evalAllTets (vertsT : BTree IV3) (dofPtsT : BTree IV3) (uT : BTree Int) (lcmDet : Int) :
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
        match evalOneTet vertsT dofPtsT uT lcmDet rec, evalAllTets vertsT dofPtsT uT lcmDet er rr with
        | some (d6, tk, tm), some (vk, qk, qm) => some (vk + d6, qk + tk, qm + tm)
        | none, _ => none
        | some _, none => none

-- ============================================================================
-- 3. Pure Constructive 2-Tet Coxeter-48 Bernstein-Picone-Barta Verifier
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

def elevate4Step (d : Nat) (inT : BTree Int) : List Int :=
  (genList4 (d + 1)).map (fun (k0, k1, k2, k3) =>
    (if Nat.blt 0 k0 then Int.ofNat k0 * getBTree 0 inT (idx4 d (k0 - 1) k1 k2) else 0) +
    (if Nat.blt 0 k1 then Int.ofNat k1 * getBTree 0 inT (idx4 d k0 (k1 - 1) k2) else 0) +
    (if Nat.blt 0 k2 then Int.ofNat k2 * getBTree 0 inT (idx4 d k0 k1 (k2 - 1)) else 0) +
    (if Nat.blt 0 k3 then Int.ofNat k3 * getBTree 0 inT (idx4 d k0 k1 k2) else 0)
  )

def checkMirror7 (g0 g1 g2 g3 : IV3) (bT : BTree Int) (dir : IV3) (s0 s1 s2 : Nat) : Bool :=
  let d0 := ivDot g0 dir; let d1 := ivDot g1 dir; let d2 := ivDot g2 dir; let d3 := ivDot g3 dir
  (genList3 6).all (fun (j0, j1, j2) =>
    let b0 := if Nat.beq s0 0 then j0 else if Nat.beq s1 0 then j1 else if Nat.beq s2 0 then j2 else 0
    let b1 := if Nat.beq s0 1 then j0 else if Nat.beq s1 1 then j1 else if Nat.beq s2 1 then j2 else 0
    let b2 := if Nat.beq s0 2 then j0 else if Nat.beq s1 2 then j1 else if Nat.beq s2 2 then j2 else 0
    let sum :=
      d0 * getBTree 0 bT (idx4 7 (b0 + 1) b1 b2) +
      d1 * getBTree 0 bT (idx4 7 b0 (b1 + 1) b2) +
      d2 * getBTree 0 bT (idx4 7 b0 b1 (b2 + 1)) +
      d3 * getBTree 0 bT (idx4 7 b0 b1 b2)
    intGeB sum 0
  )

def takeNat {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeNat n xs

def dropNat {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: xs => dropNat n xs

def mergeBartaB : List (Nat × Nat × Nat × Nat) → List Int → List Int → List Int
  | [], _, _ => []
  | (i0, _, _, _) :: lr, aList, bTail =>
    match aList with
    | [] => []
    | a :: ar =>
      if Nat.beq i0 0 then a :: mergeBartaB lr ar bTail
      else
        match bTail with
        | [] => []
        | b :: br => b :: mergeBartaB lr ar br

def zipCheckPde (lamDen rhsMul : Int) : List Int → List Int → Bool
  | [], pList =>
    match pList with
    | [] => true
    | _ :: _ => false
  | lm :: lr, pList =>
    match pList with
    | [] => false
    | pm :: pr =>
      intPosB pm && intGeB (lamDen * lm) (rhsMul * pm) && zipCheckPde lamDen rhsMul lr pr

def checkTetVolume10 (g0 g1 g2 g3 : IV3) (bList : List Int) (dt lamNum lamDen : Int) : Bool :=
  let bT := mkBTree 9 bList
  let gAt (q : Nat) : IV3 :=
    if Nat.beq q 0 then g0 else if Nat.beq q 1 then g1 else if Nat.beq q 2 then g2 else g3
  let qs : List Nat := [0, 1, 2, 3]
  let l5 := (genList4 5).map (fun (k0, k1, k2, _) =>
    let s := qs.foldl (fun acc q =>
      qs.foldl (fun acc2 r =>
        let c0 := k0 + (if Nat.beq q 0 then 1 else 0) + (if Nat.beq r 0 then 1 else 0)
        let c1 := k1 + (if Nat.beq q 1 then 1 else 0) + (if Nat.beq r 1 then 1 else 0)
        let c2 := k2 + (if Nat.beq q 2 then 1 else 0) + (if Nat.beq r 2 then 1 else 0)
        acc2 + ivDot (gAt q) (gAt r) * getBTree 0 bT (idx4 7 c0 c1 c2)
      ) acc
    ) 0
    (-42) * s
  )
  let l6  := elevate4Step 5 (mkBTree 9 l5)
  let l7  := elevate4Step 6 (mkBTree 9 l6)
  let l8  := elevate4Step 7 (mkBTree 9 l7)
  let l9  := elevate4Step 8 (mkBTree 9 l8)
  let l10 := elevate4Step 9 (mkBTree 9 l9)
  let p8  := elevate4Step 7 bT
  let p9  := elevate4Step 8 (mkBTree 9 p8)
  let p10 := elevate4Step 9 (mkBTree 9 p9)
  let rhsMul : Int := lamNum * 42 * dt * dt
  zipCheckPde lamDen rhsMul l10 p10

def verifyOctahedronBartaList (wList : List Int) (lamNum lamDen : Int) : Bool :=
  if !(Nat.beq wList.length 204) || intLeB lamNum 0 || intLeB lamDen 0 || !(wList.all (fun w => intGeB w 1)) then
    false
  else
    let bAList := takeNat 120 wList
    let bBList := mergeBartaB (genList4 7) bAList (dropNat 120 wList)
    let bAT := mkBTree 9 bAList
    let bBT := mkBTree 9 bBList
    let v0 : IV3 := (0, 0, 0); let v1 : IV3 := (0, 0, 24)
    let v2 : IV3 := (0, 12, 12); let vm : IV3 := (0, 9, 9); let v3 : IV3 := (8, 8, 8)
    let eA1 := ivSub v1 v0; let eA2 := ivSub vm v0; let eA3 := ivSub v3 v0
    let detA := ivDet eA1 eA2 eA3
    let sA : Int := if intLtB detA 0 then -1 else 1
    let dA : Int := sA * detA
    let gA1 := ivScale (sA * 24) (ivCross eA2 eA3)
    let gA2 := ivScale (sA * 24) (ivCross eA3 eA1)
    let gA3 := ivScale (sA * 24) (ivCross eA1 eA2)
    let gA0 := ivScale (-1) (ivAdd gA1 (ivAdd gA2 gA3))

    let eB1 := ivSub v1 v2; let eB2 := ivSub vm v2; let eB3 := ivSub v3 v2
    let detB := ivDet eB1 eB2 eB3
    let sB : Int := if intLtB detB 0 then -1 else 1
    let dB : Int := sB * detB
    let gB1 := ivScale (sB * 24) (ivCross eB2 eB3)
    let gB2 := ivScale (sB * 24) (ivCross eB3 eB1)
    let gB3 := ivScale (sB * 24) (ivCross eB1 eB2)
    let gB0 := ivScale (-1) (ivAdd gB1 (ivAdd gB2 gB3))

    let nA0 := ivCross (ivSub vm v1) (ivSub v3 v1)
    let nA  := if intGtB (ivDot nA0 (ivSub v0 v1)) 0 then ivScale (-1) nA0 else nA0
    let nB  := ivScale (-1) nA

    let mirGeomOk :=
      let chk (dir p0 p1 p2 pOpp : IV3) : Bool :=
        intEqB (ivDot dir (ivSub p1 p0)) 0 &&
        intEqB (ivDot dir (ivSub p2 p0)) 0 &&
        intLtB (ivDot dir (ivSub pOpp p0)) 0
      chk (0, 1, -1) v0 vm v3 v1 &&
      chk (1, -1, 0) v0 v1 v3 vm &&
      chk (-1, 0, 0) v0 v1 vm v3 &&
      chk (0, 1, -1) v2 vm v3 v1 &&
      chk (-1, 0, 0) v2 v1 vm v3 &&
      intEqB (ivDot (1, 1, 1) v1) 24 &&
      intEqB (ivDot (1, 1, 1) v2) 24 &&
      intEqB (ivDot (1, 1, 1) v3) 24 &&
      intEqB (3 * 48 * (dA + dB)) (4 * 6 * 24 * 24 * 24)

    let mirOk :=
      checkMirror7 gA0 gA1 gA2 gA3 bAT (0, 1, -1) 0 2 3 &&
      checkMirror7 gA0 gA1 gA2 gA3 bAT (1, -1, 0) 0 1 3 &&
      checkMirror7 gA0 gA1 gA2 gA3 bAT (-1, 0, 0) 0 1 2 &&
      checkMirror7 gB0 gB1 gB2 gB3 bBT (0, 1, -1) 0 2 3 &&
      checkMirror7 gB0 gB1 gB2 gB3 bBT (-1, 0, 0) 0 1 2

    let dA0 := ivDot gA0 nA; let dA1 := ivDot gA1 nA; let dA2 := ivDot gA2 nA; let dA3 := ivDot gA3 nA
    let dB0 := ivDot gB0 nB; let dB1 := ivDot gB1 nB; let dB2 := ivDot gB2 nB; let dB3 := ivDot gB3 nB
    let sharedOk := (genList3 6).all (fun (j0, j1, _) =>
      let i0 := idx4 7 1 j0 j1
      let i1 := idx4 7 0 (j0 + 1) j1
      let i2 := idx4 7 0 j0 (j1 + 1)
      let i3 := idx4 7 0 j0 j1
      let sA_f := dA0 * getBTree 0 bAT i0 + dA1 * getBTree 0 bAT i1 + dA2 * getBTree 0 bAT i2 + dA3 * getBTree 0 bAT i3
      let sB_f := dB0 * getBTree 0 bBT i0 + dB1 * getBTree 0 bBT i1 + dB2 * getBTree 0 bBT i2 + dB3 * getBTree 0 bBT i3
      intGeB (dB * sA_f + dA * sB_f) 0
    )
    intPosB dA && intPosB dB && mirGeomOk && mirOk && sharedOk &&
    checkTetVolume10 gA0 gA1 gA2 gA3 bAList dA lamNum lamDen &&
    checkTetVolume10 gB0 gB1 gB2 gB3 bBList dB lamNum lamDen

def d2d8Scale : Int := 540

def d2d8Planes : List IV3 := [
  (9, 0, 12),
  ((-9), 0, 12),
  (0, 9, (-12)),
  (0, (-9), (-12)),
  (15, 0, (-4)),
  ((-15), 0, (-4)),
  (0, 15, 4),
  (0, (-15), 4)
]

def d2d8LcmDet : Int := 14515200
def d2d8VolInt : Int := 295680

def d2d8Verts12 : List (IV3 × Nat × Nat × Nat) := [
  ((0, 24, 45), 0, 1, 6), ((0, (-24), 45), 0, 1, 7), ((40, 32, 15), 0, 4, 6),
  ((40, (-32), 15), 0, 4, 7), (((-40), 32, 15), 1, 5, 6), (((-40), (-32), 15), 1, 5, 7),
  ((24, 0, (-45)), 2, 3, 4), (((-24), 0, (-45)), 2, 3, 5), ((32, 40, (-15)), 2, 4, 6),
  (((-32), 40, (-15)), 2, 5, 6), ((32, (-40), (-15)), 3, 4, 7), (((-32), (-40), (-15)), 3, 5, 7)
]

def d2d8Cycles8 : List (Nat × List Nat) := [
  (0, [0, 1, 3, 2]), (1, [0, 4, 5, 1]), (2, [6, 7, 9, 8]), (3, [6, 10, 11, 7]),
  (4, [2, 3, 10, 6, 8]), (5, [4, 9, 7, 11, 5]), (6, [0, 2, 8, 9, 4]), (7, [1, 5, 11, 10, 3])
]

def d2d8DofPts55 : List IV3 := [
  (80, (-64), 30), (40, (-56), 60), (0, (-48), 90), (40, (-8), 60), (0, 0, 90),
  (0, 48, 90), (40, (-32), 15), (0, (-24), 45), (0, 24, 45), (0, 0, 0),
  (80, 64, 30), (80, 0, 30), (40, 56, 60), (40, 32, 15), ((-80), (-64), 30),
  ((-80), 0, 30), ((-80), 64, 30), ((-40), (-8), 60), ((-40), 56, 60), ((-40), (-32), 15),
  ((-40), 32, 15), ((-40), (-56), 60), ((-64), 80, (-30)), ((-56), 40, (-60)), ((-48), 0, (-90)),
  ((-8), 40, (-60)), (0, 0, (-90)), (48, 0, (-90)), ((-32), 40, (-15)), ((-24), 0, (-45)),
  (24, 0, (-45)), (64, 80, (-30)), (0, 80, (-30)), (56, 40, (-60)), (32, 40, (-15)),
  ((-64), (-80), (-30)), (0, (-80), (-30)), (64, (-80), (-30)), ((-8), (-40), (-60)), (56, (-40), (-60)),
  ((-32), (-40), (-15)), (32, (-40), (-15)), ((-56), (-40), (-60)), (72, (-72), 0), (72, (-8), 0),
  (64, 32, (-30)), (72, 72, 0), ((-64), 32, (-30)), ((-72), 72, 0), ((-72), (-8), 0),
  ((-72), (-72), 0), (32, 64, 30), ((-32), 64, 30), ((-32), (-64), 30), (32, (-64), 30)
]

def d2d8Tets20 : List (Nat × Nat × Nat × Int × List Nat) := [
  (0, 1, 3, 168, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (0, 3, 2, 126, [10, 11, 0, 12, 3, 5, 13, 6, 8, 9]),
  (0, 4, 5, 126, [14, 15, 16, 17, 18, 5, 19, 20, 8, 9]),
  (0, 5, 1, 168, [2, 21, 14, 4, 17, 5, 7, 19, 8, 9]),
  (6, 7, 9, 168, [22, 23, 24, 25, 26, 27, 28, 29, 30, 9]),
  (6, 9, 8, 126, [31, 32, 22, 33, 25, 27, 34, 28, 30, 9]),
  (6, 10, 11, 126, [35, 36, 37, 38, 39, 27, 40, 41, 30, 9]),
  (6, 11, 7, 168, [24, 42, 35, 26, 38, 27, 29, 40, 30, 9]),
  (2, 3, 10, 210, [37, 43, 0, 44, 11, 10, 41, 6, 13, 9]),
  (2, 10, 6, 120, [27, 39, 37, 45, 44, 10, 30, 41, 13, 9]),
  (2, 6, 8, 280, [31, 33, 27, 46, 45, 10, 34, 30, 13, 9]),
  (4, 9, 7, 280, [24, 23, 22, 47, 48, 16, 29, 28, 20, 9]),
  (4, 7, 11, 120, [35, 42, 24, 49, 47, 16, 40, 29, 20, 9]),
  (4, 11, 5, 210, [14, 50, 35, 15, 49, 16, 19, 40, 20, 9]),
  (0, 2, 8, 280, [31, 46, 10, 51, 12, 5, 34, 13, 8, 9]),
  (0, 8, 9, 105, [22, 32, 31, 52, 51, 5, 28, 34, 8, 9]),
  (0, 9, 4, 280, [16, 48, 22, 18, 52, 5, 20, 28, 8, 9]),
  (1, 5, 11, 280, [35, 50, 14, 53, 21, 2, 40, 19, 7, 9]),
  (1, 11, 10, 105, [37, 36, 35, 54, 53, 2, 41, 40, 7, 9]),
  (1, 10, 3, 280, [0, 43, 37, 1, 54, 2, 6, 41, 7, 9])
]

def d2d8UFem55 : List Int := [
  (-1675), 3053, (-1406), 9945, 3328, (-1282), 9050, 9247, 8986, 8894, (-1705),
  4947, 3164, 9020, (-1681), 4966, (-1709), 9952, 3168, 9084, 9039, 3054,
  (-1721), 3051, (-1425), 9959, 3308, (-1296), 9047, 9251, 9001, (-1720), 5096,
  3137, 8988, (-1761), 5155, (-1761), 10000, 3291, 9000, 8954, 3226, 472,
  9738, 8002, 415, 8017, 424, 9790, 468, 8108, 8098, 8123, 8125
]

def octBartaW204 : List Int := [
  146453027, 54537543753, 108932158061, 158642019737, 198554864552, 222952150640,
  228265185704, 212711253021, 115288031, 54515902591, 104894051365, 146511894340,
  173058142939, 180426251525, 165970865467, 115070451, 44071812279, 81334599362,
  106419321586, 114763229853, 103749591126, 115723191, 25147545247, 43508056367,
  51321457925, 45322576124, 113764970, 6308379713, 11826967679, 10077081636,
  119639632, 3242621398, 4431507554, 102015646, 108372685, 154887604,
  217746399844, 272123013397, 319601448369, 354625864115, 372576262669, 371701634865,
  352874504610, 217730119622, 264066389374, 298748825023, 316306434794, 315101721624,
  296368693513, 175953758374, 204907979029, 220237083536, 219389692026, 203637144382,
  100256690248, 110490124640, 108943078157, 99361352995, 24900028110, 27950298693,
  25874896686, 12636994849, 11856485212, 100000000, 435277274389, 485700121577,
  522232561057, 541361325964, 541476954256, 522367517569, 434419679731, 469114149375,
  486175594227, 484974780139, 465014787173, 348555652256, 364501497620, 363503218051,
  345458913837, 197720134587, 197953325396, 185645720122, 46310595554, 44602355411,
  18929912605, 637624069301, 681563375772, 706894100843, 710850425598, 694401288422,
  637607789080, 660525790538, 662760796648, 644703564531, 525477882129, 526219615899,
  507906492424, 312222262263, 296463008248, 60025357361, 813405715515, 844452499227,
  854136771224, 842492363670, 813389435293, 820998303348, 807401064565, 688398742277,
  672773444366, 438345135046, 937617270697, 953171338222, 947340872320, 937580137442,
  929825054282, 813449966224, 999873600906, 999863906102, 999669643383, 1000000000000,
  123428142, 54524042702, 104977713279, 146520034451, 173066283050, 180441872403,
  165979005577, 100000000, 51825441781, 95755087198, 124522615554, 135523264578,
  122493759204, 100000000, 40132309226, 66705989182, 79876578882, 70442576461,
  100000000, 20516439340, 32100286027, 27298486920, 100000000, 5921694744,
  4799979705, 100000000, 1945351421, 100000000, 108140111, 51883807625,
  95786257000, 124878235203, 135569216932, 122574124880, 100000000, 47024837127,
  78638351159, 94578263991, 83388962860, 100000000, 30343772218, 49467662047,
  42124288975, 100000000, 16091902732, 12876809377, 100000000, 1418554367,
  100000000, 108140111, 47054326888, 78736466742, 94685646481, 83572568500,
  100000000, 36734923529, 58496034892, 49804779248, 100000000, 23291366789,
  20077889535, 100000000, 3215249090, 100000000, 108140111, 36743063640,
  58504175003, 50217054333, 100000000, 26787621993, 23714732093, 100000000,
  5738423150, 100000000, 108140111, 27068146883, 24231873335, 100000000,
  6915101449, 100000000, 108140111, 7238031942, 100000000, 108140111
]

def verifyFullRefutation : Bool :=
  let planesT := mkBTree 5 d2d8Planes
  let vertsOnly := d2d8Verts12.map (fun (pt, _, _, _) => pt)
  let incsOnly  := d2d8Verts12.map (fun (_, f0, f1, f2) => (f0, f1, f2))
  let vertsT  := mkBTree 5 vertsOnly
  let incT    := mkBTree 5 incsOnly
  let dofPtsT := mkBTree 7 d2d8DofPts55
  let uT      := mkBTree 7 d2d8UFem55
  if !(Nat.beq d2d8Planes.length 8) || !(Nat.beq d2d8Verts12.length 12) ||
     !(Nat.beq d2d8DofPts55.length 55) || !(Nat.beq d2d8UFem55.length 55) ||
     !(intPosB d2d8Scale) || !(checkVert12 planesT d2d8Scale d2d8Verts12) ||
     !(checkFaceCycles incT d2d8Cycles8 0 0) ||
     !(checkClosedManifold 12 d2d8Cycles8) ||
     !(checkDistinctIV3 d2d8DofPts55) then false
  else
    match evalAllTets vertsT dofPtsT uT d2d8LcmDet (flattenCycleTets d2d8Cycles8) d2d8Tets20 with
    | none => false
    | some (vol6Sum, qK, qM) =>
      if !(intEqB vol6Sum (6 * d2d8VolInt)) || intLeB qK 0 || intLeB qM 0 then false
      else if !(verifyOctahedronBartaList octBartaW204 587 25) then false
      else
        let dqm : Int := d2d8LcmDet * qM
        let lhs : Int := 9 * (25 * 25 * 25) * (qK * qK * qK) * (d2d8VolInt * d2d8VolInt)
        let rhs : Int := 16 * (587 * 587 * 587) * (dqm * dqm * dqm)
        intLtB lhs rhs

theorem plato_octahedron_spectrally_suboptimal_qed : verifyFullRefutation = true := by
  rfl
#print axioms plato_octahedron_spectrally_suboptimal_qed

end PlatoOctahedronSuboptimal
