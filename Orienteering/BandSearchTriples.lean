import Orienteering.BandSearchFind

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary.Generate Meter Poly
variable {X Y Z T : Type} {i j k : Nat}

def triples (f : X → Y → Z → T) (xs : List X) (ys : List Y) (zs : List Z) :
    Meter.Result (List T) :=
  let p := productRows Prod.mk zs ys
  let q := productRows (fun x yz => f x yz.1 yz.2) p.out xs
  ⟨q.out,p.work+q.work+3⟩

def tripleCost (i j k : Nat) := j*(k*4+4)+1 + (i*(j*k*4+4)+1)+3

theorem triples_eq (f : X → Y → Z → T) (xs : List X) (ys : List Y) (zs : List Z) :
    (triples f xs ys zs).out = xs.flatMap (fun x => ys.flatMap fun y => zs.map (f x y)) ∧
    (triples f xs ys zs).work = tripleCost xs.length ys.length zs.length := by
  have eq : (productRows Prod.mk zs ys).out = pairsOf ys zs := (product_eq ..).1
  constructor
  · simp only [triples,(product_eq ..).1,List.map_flatMap,List.map_map,Function.comp_def]
  simp only [triples,(product_eq ..).2,eq,pairs_size,tripleCost]

theorem triple_le (f : X → Y → Z → T) {xs : List X} {ys : List Y} {zs : List Z}
    (a : xs.length ≤ i) (b : ys.length ≤ j) (c : zs.length ≤ k) :
    (triples f xs ys zs).work ≤ tripleCost i j k := by
  rw [(triples_eq ..).2]
  unfold tripleCost
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul b (Nat.add_le_add (Nat.mul_le_mul_right _ c)
      (Nat.le_refl _))) (Nat.le_refl _))
    (Nat.add_le_add (Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.mul_le_mul b c)) (Nat.le_refl _))) (Nat.le_refl _))) (Nat.le_refl _)

theorem triple_poly {f g h : Nat → Nat} (p : Poly f) (q : Poly g) (r : Poly h) :
    Poly (fun n => tripleCost (f n) (g n) (h n)) :=
  (((q.times ((r.times (constant 4)).plus (constant 4))).plus (constant 1)).plus
    ((p.times (((q.times r).times (constant 4)).plus (constant 4))).plus
      (constant 1))).plus (constant 3)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
