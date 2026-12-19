import Target

def EPRCertificate.vertices : List Nat := List.range 6

def EPRCertificate.states : List Nat := List.range 64

def EPRCertificate.edges : List (Nat × Nat) :=
  [(0,1), (0,2), (0,3), (1,4), (1,5)]

def EPRCertificate.bit (state vertex : Nat) : Nat := state / 2^vertex % 2

def EPRCertificate.edgeEntry (row column : Nat) (edge : Nat × Nat) : Nat :=
  let (p,q) := edge
  let y := EPRCertificate.bit row
  let x := EPRCertificate.bit column
  if y p = y q && x p = x q &&
      EPRCertificate.vertices.all (fun i => (i == p) || (i == q) || (y i == x i)) then
    2 ^ (2 - y p - x p)
  else 0

def EPRCertificate.entry (row column : Nat) : Nat :=
  (EPRCertificate.edges.map (EPRCertificate.edgeEntry row column)).sum

def EPRCertificate.rowSum (row : Nat) : Nat :=
  ((EPRCertificate.states.drop 1).map (EPRCertificate.entry row)).sum

def EPRCertificate.weight (row : Nat) : Nat :=
  if row = 0 then 0 else max 1 (EPRCertificate.rowSum row / 6)

def EPRCertificate.weightedRow (row : Nat) : Nat :=
  (EPRCertificate.states.map fun i => EPRCertificate.entry row i * EPRCertificate.weight i).sum

theorem EPRCertificate.vacuum : EPRCertificate.entry 0 0 = 20 := by decide

theorem EPRCertificate.weightedRows :
    (EPRCertificate.states.drop 1).all (fun i =>
      EPRCertificate.weightedRow i ≤ 19 * EPRCertificate.weight i) = true := by decide +kernel

def EPRCertificate.amplitude (state : Nat) : Nat :=
  let b := EPRCertificate.bit state
  match b 0, b 1, b 2 + b 3, b 4 + b 5 with
  | 0, 0, 0, 0 => 1000000000000000
  | 0, 0, 1, 1 => 8942179087130
  | 0, 0, 2, 2 => 136748346620
  | 0, 1, 0, 1 => 171232824560490
  | 0, 1, 1, 2 => 2452435031309
  | 1, 0, 1, 0 => 171232824560490
  | 1, 0, 2, 1 => 2452435031309
  | 1, 1, 0, 0 => 97255575326164
  | 1, 1, 1, 1 => 37858301388951
  | 1, 1, 2, 2 => 1200949534669
  | _, _, _, _ => 0

def EPRCertificate.residual (state : Nat) : Int :=
  (10^14 : Int) *
      ((EPRCertificate.states.map fun col =>
        EPRCertificate.entry state col * EPRCertificate.amplitude col).sum : Nat) -
    4 * 539109343678406 * (EPRCertificate.amplitude state : Int)

theorem EPRCertificate.residualBound :
    (EPRCertificate.states.map fun row => EPRCertificate.residual row ^ 2).sum <
      16 * 10^34 := by decide +kernel

def EPRCertificate.complexMul (a b : Int × Int) : Int × Int :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def EPRCertificate.complexAdd (a b : Int × Int) : Int × Int :=
  (a.1 + b.1, a.2 + b.2)

def EPRCertificate.squareNorm (a : Int × Int) : Int := a.1^2 + a.2^2

def EPRCertificate.centerNum : Int × Int := (175105, 981180)
def EPRCertificate.leafNum : Int × Int := (-379834, 921467)

def EPRCertificate.monomialNum (state : Nat) : Int × Int :=
  (List.range 5).foldl (fun acc i => EPRCertificate.complexMul acc
    (if EPRCertificate.bit state i = 0 then (1000000, 0)
     else if i < 2 then EPRCertificate.centerNum else EPRCertificate.leafNum)) (1,0)

def EPRCertificate.affineNum (lastBit : Nat) : Int × Int :=
  EPRCertificate.states.foldl (fun acc state =>
    if EPRCertificate.bit state 5 = lastBit then
      let weight := (EPRCertificate.vertices.map (EPRCertificate.bit state)).sum
      let scale : Int := (EPRCertificate.amplitude state * 2 ^ (weight / 2) : Nat)
      let term := EPRCertificate.monomialNum state
      EPRCertificate.complexAdd acc (scale * term.1, scale * term.2)
    else acc) (0,0)

theorem EPRCertificate.centerBound :
    EPRCertificate.squareNorm EPRCertificate.centerNum * 500^2 < 499^2 * 10^12 := by decide

theorem EPRCertificate.leafBound :
    EPRCertificate.squareNorm EPRCertificate.leafNum * 500^2 < 499^2 * 10^12 := by decide

theorem EPRCertificate.interceptBound :
    EPRCertificate.squareNorm (EPRCertificate.affineNum 0) <
      85^2 * 10^84 := by decide

theorem EPRCertificate.slopeBound :
    852^2 * 10^82 <
      EPRCertificate.squareNorm (EPRCertificate.affineNum 1) := by decide
