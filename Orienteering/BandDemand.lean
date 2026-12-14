import Orienteering.CarveMaximum

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Refine

/-- The same list of directed demand lists is available before a comparison
walk, a multiplier or an orientation of that walk has been chosen. -/
def choices (I : Instance V) (k : Nat) :=
  words (pairsOf I.vertices I.vertices) k

def demands (I : Instance V) (x y : V) (k : Nat) :=
  (choices I k).map (requests x y)

theorem listed (I : Instance V) (x y : V) (len : qs.length ≤ k) :
    qs ∈ choices I k ∧ requests x y qs ∈ demands I x y k := by
  have h := word_mem (pairsOf I.vertices I.vertices) qs k
    (fun ⟨u,v⟩ => pairs_mem.mpr ⟨I.complete u,I.complete v⟩) len
  exact ⟨h,List.mem_map.mpr ⟨qs,h,rfl⟩⟩

theorem demand_count (I : Instance V) (x y : V) (k : Nat) :
    (demands I x y k).length ≤ Refine.listBound (I.vertices.length*I.vertices.length) k := by
  rw [demands,List.length_map,choices,← pairs_size]
  exact words_size ..

theorem demand_width (h : es ∈ demands I x y k) : es.length ≤ 2*k+1 := by
  obtain ⟨us,m,rfl⟩ := List.mem_map.mp h
  have len : us.length ≤ k := Landmark.word_length m
  have size : (requests x y us).length = 2*us.length+1 := by
    clear h m len
    induction us generalizing y with
    | nil => rfl
    | cons e us ih =>
      obtain ⟨l,r⟩ := e
      rw [requests,List.length_cons,List.length_cons,ih,List.length_cons]
      omega
  omega

theorem uniform_demands (k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) (I : Instance V) (x y : V),
      (demands I x y k).length ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := Refine.list_poly (Poly.input.times Poly.input) k
  exact ⟨C,d,fun _ I x y => Nat.le_trans (demand_count I x y k) (h _)⟩

end Orienteering.Discount.Carve.Band
