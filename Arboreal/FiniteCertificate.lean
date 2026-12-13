import Mathlib
import Std.Data.HashMap

namespace Arboreal.FiniteCertificate

/-!
Executable reconstruction of the signed finite coefficient certificate.
A partition is a list assigning to each vertex the least label of its
block. Nat monomial keys have carry-free mixed radices; all coefficient
arithmetic uses arbitrary-precision Int. No external certificate input.
The graph-to-enumeration equivalence is a separate proof obligation.
-/

abbrev Poly := Std.HashMap Nat Int

def empty : Poly := Std.HashMap.emptyWithCapacity

def add (p : Poly) (k : Nat) (v : Int) : Poly :=
  p.insert k (p.getD k 0 + v)

def bit (s i : Nat) : Bool := s / 2^i % 2 == 1

def pop (m s : Nat) : Nat :=
  ((List.range m).filter (fun i => bit s i)).length

def partitions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (partitions n).flatMap fun p =>
      (p.eraseDups ++ [n]).map fun a => p ++ [a]

def attach (m : Nat) (p : List Nat) (s : Nat) : Option (List Nat) :=
  let touched := ((List.range m).filter (fun i => bit s i)).map (fun i => p[i]!)
  if touched.eraseDups.length != touched.length then none
  else match touched with
  | [] => some p
  | a :: rest =>
      let root := rest.foldl min a
      some (p.map (fun i => if touched.contains i then root else i))

def locate (x : List Nat) : List (List Nat) → Nat → Option Nat
  | [], _ => none
  | p :: ps, i => if p == x then some i else locate x ps (i+1)

def rowKey (m s : Nat) : Nat :=
  (List.range (m-1)).foldl
    (fun k i => if bit s (i+1) then k+(4*m+1)^i else k) 0

def colKey (m s : Nat) : Nat :=
  pop m (s - s%2) + (2*m+1)*(s%2)

structure Arc where
  dst : Nat
  row : Nat
  multiplicity : Int
  deriving Inhabited

structure Profile where
  a : Nat
  b : Nat
  cost : Nat
  arcs : Array (Array Arc)
  deriving Inhabited

structure Prepared where
  m : Nat
  pn : Nat
  start : Nat
  stride : Nat
  profiles : Array Profile
  terminal : Array (Array (Nat × Int))

def prepare (m : Nat) : Prepared := Id.run do
  let ps := partitions m
  let pn := ps.length
  let masks := List.range (2^m)
  let mut jump : Array (Array (Option Nat)) := #[]
  for p in ps do
    jump := jump.push ((masks.map fun s =>
      (attach m p s).bind (fun q => locate q ps 0)).toArray)
  let mut profiles : Array Profile := #[]
  let nn := pn*pn
  for a in List.range (2*(m-1)+1) do
    for b in List.range 3 do
      let mut choices : Array (Nat × Nat × Nat) := #[]
      for s in masks do
        for t in masks do
          if pop m (s-s%2) + pop m (t-t%2) == a &&
             s%2 + t%2 == b && decide (max (pop m s) (pop m t) >= 2) then
            choices := choices.push (s,t,rowKey m s + rowKey m t)
      if !choices.isEmpty then
        let mut arcs : Array (Array Arc) := #[]
        for p in List.range pn do
          for q in List.range pn do
            let mut grouped : Poly := empty
            for (s,t,r) in choices do
              match (jump[p]!)[s]!, (jump[q]!)[t]! with
              | some u, some v =>
                grouped := add grouped (r*nn+u*pn+v) 1
              | _, _ => pure ()
            arcs := arcs.push ((grouped.toList.map fun (k,c) =>
              { dst := k%nn, row := k/nn, multiplicity := c : Arc }).toArray)
        profiles := profiles.push {a := a, b := b, cost := max 1 (a+b-2), arcs := arcs}
  let stride := (4*m+1)^(m-1)
  let radix := 3*(2*m+1)
  let mut ends : Array (Array Poly) := #[]
  for p in List.range pn do
    let mut cls : Array Poly := #[empty,empty,empty,empty]
    for s in masks do
      match (jump[p]!)[s]! with
      | none => pure ()
      | some u =>
        for t in masks do
          match (jump[u]!)[t]! with
          | none => pure ()
          | some _ =>
            let pattern := s%2 + (if bit t 1 then 2 else 0)
            let a := s - s%2
            let b := t%2
            let extra := (List.range (m-2)).foldl (fun k i =>
              if bit t (i+2) then k+3^i else k) 0
            let key := rowKey m a + rowKey m b +
              stride*(colKey m a + radix*colKey m b + radix*radix*extra)
            cls := cls.set! pattern (add cls[pattern]! key 1)
    ends := ends.push cls
  let mut terminal : Array (Array (Nat × Int)) := #[]
  for p in List.range pn do
    for q in List.range pn do
      let mut h : Poly := empty
      for (a,x) in ((ends[p]!)[1]!).toList do
        for (b,y) in ((ends[q]!)[2]!).toList do
          h := add h (a+b) (x*y)
      for (a,x) in ((ends[p]!)[0]!).toList do
        for (b,y) in ((ends[q]!)[3]!).toList do
          h := add h (a+b) (-x*y)
      terminal := terminal.push ((h.toList.filter (fun (_,c) => c != 0)).toArray)
  return {
    m := m
    pn := pn
    start := (locate (List.range m) ps 0).getD pn
    stride := stride
    profiles := profiles
    terminal := terminal }

def advance (d : Prepared) (dp : Poly) (p : Profile) : Poly := Id.run do
  let nn := d.pn*d.pn
  let mut result : Poly := empty
  for (k,x) in dp.toList do
    for arc in p.arcs[k%nn]! do
      result := add result ((k/nn+arc.row)*nn+arc.dst) (x*arc.multiplicity)
  return result

def terminalPolynomial (d : Prepared) (dp : Poly) : Poly := Id.run do
  let nn := d.pn*d.pn
  let mut result : Poly := empty
  for (k,x) in dp.toList do
    for (b,y) in d.terminal[k%nn]! do
      result := add result (k/nn+b) (x*y)
  return result

structure Stats where
  nodes : Nat := 0
  positive : Nat := 0
  negative : Nat := 0
  zeros : Nat := 0
  maximum : Int := 0
  deriving BEq, Repr

def Stats.combine (a b : Stats) : Stats :=
  {nodes := a.nodes+b.nodes, positive := a.positive+b.positive,
    negative := a.negative+b.negative, zeros := a.zeros+b.zeros,
    maximum := max a.maximum b.maximum}

def score (p : Poly) : Stats := Id.run do
  let mut s : Stats := {nodes := 1}
  for (_,v) in p.toList do
    s := { s with
      positive := s.positive + (if v > 0 then 1 else 0)
      negative := s.negative + (if v < 0 then 1 else 0)
      zeros := s.zeros + (if v == 0 then 1 else 0)
      maximum := max s.maximum v }
  return s

def visit (d : Prepared) : Nat → Nat → Nat → Poly → Stats
  | 0, _, _, dp => score (terminalPolynomial d dp)
  | fuel+1, first, budget, dp => Id.run do
    let mut result := score (terminalPolynomial d dp)
    for j in [first:d.profiles.size] do
      let p := d.profiles[j]!
      if p.cost <= budget then
        let dpNext := advance d dp p
        if !dpNext.isEmpty then
          result := result.combine (visit d fuel j (budget-p.cost) dpNext)
    return result

def initial (d : Prepared) : Poly :=
  add empty (d.start*d.pn+d.start) 1

def compute (m : Nat) : Nat × Nat × Int × Stats :=
  let d := prepare m
  let dp := initial d
  let radix := 3*(2*m+1)
  let lowerKey := 1+d.stride*(1+radix*(2*m+1))
  (d.pn, d.profiles.size, (terminalPolynomial d dp).getD lowerKey 0,
    visit d (2*m-2) 0 (2*m-2) dp)

def checkFour : Bool :=
  let expected : Stats := { nodes := 1165, positive := 30613, negative := 0, zeros := 115442, maximum := 13440 }
  compute 4 == (15,17,1,expected)

def checkFive : Bool :=
  let expected : Stats := { nodes := 5813, positive := 1995021, negative := 0, zeros := 5991142, maximum := 266112000 }
  compute 5 == (52,23,1,expected)

-- Native decision reflects Lean's own executable computation. This is
-- not a pure kernel-reduction check and does not establish semantic
-- equivalence to the weighted-forest measure.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem width_four_certificate : checkFour = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem width_five_certificate : checkFive = true := by
  native_decide

#print axioms width_four_certificate
#print axioms width_five_certificate

end Arboreal.FiniteCertificate
