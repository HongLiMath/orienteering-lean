import Orienteering.BandFixed

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}
open Refine Poly

theorem row_length (mem : b ∈ rows s I a R H k) :
    (visits b).length ≤ I.vertices.length+2 := by
  obtain ⟨g,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp m
  have lim : w.length ≤ I.vertices.length :=
    (s.list_short (masked I a R H k g) a p.1 p.2 R w h).2
  simp only [visits,route,List.length_cons,List.length_nil,List.length_append]
  omega

theorem itinerary_size (mem : bs ∈ menu s I a R H k) :
    (itinerary bs).length ≤ k * (I.vertices.length+2) := by
  have len : bs.length ≤ k := Landmark.word_length mem
  have sub : bs ⊆ rows s I a R H k := by
    have general {Y : Type} (ys : List Y) (n : Nat) (us : List Y)
        (h : us ∈ words ys n) : us ⊆ ys := by
      induction n generalizing us with
      | zero =>
        have : us = [] := List.mem_singleton.mp h
        rw [this]; exact List.nil_subset _
      | succ n ih =>
        rcases List.mem_cons.mp h with rfl|m
        · exact List.nil_subset _
        obtain ⟨y,my,m⟩ := List.mem_flatMap.mp m
        obtain ⟨zs,mz,rfl⟩ := List.mem_map.mp m
        exact List.cons_subset.mpr ⟨my,ih _ mz⟩
    exact general _ _ _ mem
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ ?_)
  · exact fun _ m => row_length (sub (List.mem_reverse.mp m))
  rwa [List.length_reverse]

theorem routes_size (mem : xs ∈ routes s I a R k) :
    xs.length ≤ (k+1)*(I.vertices.length+2) := by
  rcases List.mem_append.mp mem with m | m
  · obtain ⟨bs,h,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans (itinerary_size h) (Nat.mul_le_mul_right _ (Nat.le_succ k))
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  have bound := (s.list_short I a p.1 p.2 R w mw).2
  simp only [route,List.length_cons,List.length_nil,List.length_append,Nat.add_mul,Nat.one_mul]
  omega

end Orienteering.Discount.Carve.Band
