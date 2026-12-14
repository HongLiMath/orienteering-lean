import Orienteering.BandRow

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
open Refine Poly

def rows (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R H : Rat) (k : Nat) :=
  (choices I k).flatMap fun qs =>
    let J := masked I a R H k qs
    (pairsOf I.vertices I.vertices).flatMap fun p =>
      (s.library J a R p.1 p.2).map fun w => (⟨qs,p.1,p.2,w⟩ : Row V)

def menu (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R H : Rat) (k : Nat) := words (rows s I a R H k) k

theorem Represents.member {b : Row V} (h : Represents s I a R t H k ys b)
    (le : b.pairs.length ≤ k) : b ∈ rows s I a R H k := by
  obtain ⟨xs,pre,post,l,r,_,_,_,_,_,_,m,_⟩ := h
  exact List.mem_flatMap.mpr ⟨b.pairs,(listed I b.x b.y le).1,
    List.mem_flatMap.mpr ⟨(b.x,b.y),pairs_mem.mpr ⟨I.complete _,I.complete _⟩,
      List.mem_map.mpr ⟨b.walk,m,rfl⟩⟩⟩

def rowCap (s : Scales slots (variationFactor q) E) (k N : Nat) :=
  Refine.listBound (N*N) k * ((N*N) * s.listBound N)

theorem row_count (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R H : Rat) (k : Nat) :
    (rows s I a R H k).length ≤ rowCap s k I.vertices.length := by
  have bound : (choices I k).length ≤ Refine.listBound (I.vertices.length*I.vertices.length) k := by
    rw [choices,← pairs_size]
    exact words_size ..
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ bound)
  intro b _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq (pairs_size ..)))
  intro p _
  rw [List.length_map]
  exact s.list_count (masked I a R H k b) a p.1 p.2 R

theorem listBound_mono {l m : Nat} (less : l ≤ m) (k : Nat) :
    Refine.listBound l k ≤ Refine.listBound m k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Refine.listBound,Refine.listBound]
    exact Nat.add_le_add_left (Nat.mul_le_mul less ih) 1

theorem menu_count (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R H : Rat) (k : Nat) :
    (menu s I a R H k).length ≤ Refine.listBound (rowCap s k I.vertices.length) k := by
  exact Nat.le_trans (words_size ..) (listBound_mono (row_count s I a R H k) k)

theorem uniform_menu (s : Scales slots (variationFactor q) E) (k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a : V) (R H : Rat),
      (menu s I a R H k).length ≤ C*(I.vertices.length+1)^d := by
  have square := input.times input
  have poly : Poly (rowCap s k) :=
    (Refine.list_poly square k).times (square.times s.list_poly)
  obtain ⟨C,d,h⟩ := Refine.list_poly poly k
  exact ⟨C,d,fun _ _ I a R H => Nat.le_trans (menu_count s I a R H k) (h _)⟩

end Orienteering.Discount.Carve.Band
