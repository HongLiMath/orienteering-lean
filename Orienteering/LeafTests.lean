import Orienteering.LeafScan
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

open Poly
def spanCheck (j : Nat) (bs : List (V → Bool)) (xs : List V) (p r : V → Bool) :=
  checkAll (fun b => checkAll (fun u => checkAll (fun w => checkAll (fun z =>
    ⟨decide (r u = true → b u = true → p w = true → ¬ r w = true → b w = true →
        p z = true → b z = true),7*j+16⟩) xs) xs) xs) bs

def spanCost (n j : Nat) :=
  spanWork n (spanWork n (spanWork n (spanWork n (7*j+16))))

omit [DecidableEq V] in
theorem span_out (j : Nat) (bs : List (V → Bool)) (xs : List V) (p r : V → Bool) :
    (spanCheck j bs xs p r).out = testSpan bs xs p r := by
  simp only [spanCheck,check_out,testSpan,every]

omit [DecidableEq V] in
theorem span_le (hb : bs.length ≤ n) (hx : xs.length ≤ n) (j : Nat) (p r : V → Bool) :
    (spanCheck j bs xs p r).work ≤ spanCost n j :=
  check_work hb (fun _ => check_work hx (fun _ => check_work hx (fun _ => check_work hx
    (fun _ => Nat.le_refl _))))

/-- A single scan with two mask lookups per vertex. -/
def two (n j : Nat) := spanWork n (2*j+4)

def before (j : Nat) (I : Instance V) (f : Wood V) (ps : List (V → Bool))
    (xs : List V) (p r : V → Bool) :=
  checkAll (fun b =>
    let z := leaf j f.links xs b
    ⟨decide (included I b p = true → disjoint I r b = true → z.out = true → False),
      2*two I.vertices.length j + z.work + 6⟩) ps

def beforeWork (n j : Nat) := spanWork n (2*two n j + leafWork n j + 6)

theorem before_eq (j : Nat) (I : Instance V) (f : Wood V) (ps : List (V → Bool))
    (xs : List V) (p r : V → Bool) :
    (before j I f ps xs p r).out = priority I f ps xs p r := by
  simp only [before,check_out,leaf_out,priority]

theorem two_le (le : m ≤ n) (j : Nat) : two m j ≤ two n j :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _

theorem before_le (hi : I.vertices.length ≤ n) (he : f.links.length ≤ n)
    (hp : ps.length ≤ n) (hx : xs.length ≤ n) (j : Nat) (p r : V → Bool) :
    (before j I f ps xs p r).work ≤ beforeWork n j :=
  check_work hp (fun b => Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (two_le hi j)) (leaf_work _ he hx j b)) _)

def part (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p r : V → Bool) : Result Bool :=
  let a := leaf j f.links xs r
  let b := before j I f ps xs p r
  let c := spanCheck j bs xs p r
  ⟨included I r p && (a.out && (proper xs p r && (b.out && (isRule I ps r || c.out)))),
    two I.vertices.length j + a.work + two xs.length j + b.work +
      spanWork ps.length (two I.vertices.length j) + c.work + 12⟩

def partWork (n j : Nat) :=
  two n j + leafWork n j + two n j + beforeWork n j + spanWork n (two n j) + spanCost n j + 12

structure Sizes (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (n : Nat) : Prop where
  vertices : I.vertices.length ≤ n
  links : f.links.length ≤ n
  blocks : bs.length ≤ n
  rules : ps.length ≤ n

theorem part_eq (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p r : V → Bool) :
    (part j I f bs ps xs p r).out = testPart I f bs ps xs p r := by
  simp only [part,leaf_out,before_eq,span_out,testPart]

theorem part_le (sizes : Sizes I f bs ps n) (hx : xs.length ≤ n) (j : Nat) (p r : V → Bool) :
    (part j I f bs ps xs p r).work ≤ partWork n j := by
  obtain ⟨hi,he,hb,hp⟩ := sizes
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (two_le hi j) (leaf_work _ he hx j r)) (two_le hx j))
    (before_le hi he hp hx j p r))
    (Nat.add_le_add_right (Nat.mul_le_mul hp (Nat.add_le_add_right (two_le hi j) _)) _))
    (span_le hb hx j p r)) _

def pickRun (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) := first (part j I f bs ps xs p) bs

theorem pick_eq (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) : (pickRun j I f bs ps xs p).out = pick I f bs ps xs p := by
  simp only [pickRun,first_out,part_eq,pick]

theorem pick_le (sizes : Sizes I f bs ps n) (hx : xs.length ≤ n) (j : Nat) (p : V → Bool) :
    (pickRun j I f bs ps xs p).work ≤ spanWork n (partWork n j)+2 :=
  Nat.add_le_add_right (select_work sizes.blocks (part_le sizes hx j p)) _

end Orienteering.Growth.Param.Wood.Measure
