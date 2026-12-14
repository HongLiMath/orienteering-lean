import Orienteering.BandItinerary

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}
open Refine Poly

def routes (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R : Rat) (k : Nat) :=
  (menu s I a R (8*R) k).map itinerary ++
  (pairsOf I.vertices I.vertices).flatMap fun p =>
    (s.library I a R p.1 p.2).map (route p.1 p.2)

def routeBound (s : Scales slots (variationFactor q) E) (k n : Nat) :=
  Refine.listBound (rowCap s k n) k + (n*n)*s.listBound n

theorem routes_poly (s : Scales slots (variationFactor q) E) (k : Nat) :
    Poly (routeBound s k) := by
  have sq := input.times input
  have p : Poly (rowCap s k) := (Refine.list_poly sq k).times (sq.times s.list_poly)
  exact (Refine.list_poly p k).plus (sq.times s.list_poly)

theorem routes_le (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R : Rat) (k : Nat) :
    (routes s I a R k).length ≤ routeBound s k I.vertices.length := by
  rw [routes,List.length_append,List.length_map]
  apply Nat.add_le_add (menu_count ..)
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq (pairs_size ..)))
  intro p _
  rw [List.length_map]
  exact s.list_count I a p.1 p.2 R

theorem single_route (s : Scales slots (variationFactor q) E) (k : Nat)
    (m : ys ∈ s.library I a R i j) : route i j ys ∈ routes s I a R k :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨(i,j),pairs_mem.mpr ⟨I.complete i,I.complete j⟩,List.mem_map.mpr ⟨ys,m,rfl⟩⟩))

theorem extend_single (I : Instance V) (a : V) (sub : List.IsInfix (route x y ys) (route i j xs))
    (h : length I x y vs + (I.d a y - I.d a x) + L ≤ 2*length I x y ys) :
    reward I x y vs ≤ reward I i j (route x y vs) ∧
    length I i j (route x y vs) + (I.d a j - I.d a i) + L ≤ 2*length I i j xs := by
  constructor
  · exact value_mono I (fun _ m => .tail _ (List.mem_append.mpr (.inl m)))
  obtain ⟨pre,post,eq⟩ := sub
  have whole := repeat_ends I i j xs
  rw [← eq,via] at whole
  have mid := via I i x y j [] vs []
  simp only [List.nil_append,List.append_nil,length] at mid
  have := bridge I a i x pre
  have := bridge I a y j post
  grind

end Orienteering.Discount.Carve.Band
