import Orienteering.BandAxisGather

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n}

variable {z₀ : Node V n}

open Carve.Band.Boundary

omit [DecidableEq V] in
theorem head_bound (I : Instance V) (m : y ∈ x::xs) :
    I.d x y ≤ Strip.along I.d (x::xs) := by
  rcases List.mem_cons.mp m with rfl|m
  · rw [I.diag]
    exact along_sub I y (List.nil_sublist _)
  have h := along_sub I x (List.singleton_sublist.mpr m)
  simpa only [Strip.along,Rat.add_zero] using h

theorem refined_radius (nd : (x::xs).Nodup) (pos : 0 ≤ R)
    (sm : Strip.Small I a R (x::xs)) (lim : Strip.Limited I a R (x::xs))
    (scale : R ≤ ((n+1:Nat):Rat)*(131072*β)) :
    ∀ z ∈ refined n (x::xs), (subdivide I n).d (.inl x) z ≤ envelope (subdivide I n) β := by
  intro z m
  have order : (x::xs).length * (n+1) ≤ (subdivide I n).vertices.length := by
    have all := nodup_bound (x::xs) I.vertices nd (fun {_} _ => I.complete _)
    change _ ≤ (Refine.all I n).length
    rw [all_length,Nat.mul_succ,Nat.add_comm _ (x::xs).length]
    have enough : 1 ≤ I.vertices.length := Nat.le_trans (Nat.succ_pos _) all
    have more := Nat.mul_le_mul_right n (Nat.le_trans all
      (show I.vertices.length ≤ I.vertices.length*I.vertices.length by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left I.vertices.length enough))
    rw [Nat.mul_assoc] at more
    exact Nat.add_le_add all more
  have h := head_bound (subdivide I n) (x := .inl x) (xs := Refine.expand n x xs) m
  rw [expand_length] at h
  apply Rat.le_trans (Rat.le_trans h (Strip.small_bound pos lim sm).2)
  unfold envelope
  have np : 0 < ((n+1:Nat):Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
  have bp : 0 ≤ 131072*β := by
    by_cases neg : 131072*β < 0
    · have h := Rat.mul_lt_mul_of_pos_left neg np
      rw [Rat.mul_zero] at h
      grind
    exact Rat.not_lt.mp neg
  have lhs := Rat.mul_le_mul_of_nonneg_left scale
    (Rat.natCast_nonneg (a := (x::xs).length))
  have rhs := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr order) bp
  rw [Rat.natCast_mul] at rhs
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
