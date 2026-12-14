import Orienteering.LandmarkDraft

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}

variable (par : Parameters c R) (pw : WithinStrip I a R x y zs)
    (long : LongSegment I c u v xs) (seg : List.IsInfix (route u v xs) (route x y zs))

variable (all : Equipped c I a z' R book) (ad : Assigned I a z' book i₀ i₁ x (route x y zs))
    (ord : OrderedAt I a z' book i₀ i₁ x y R)


include pw seg all ad ord in
theorem break_partition (cut : BreakAt c I a x y R zs u v xs) :
    ∃ ls i j rs k, route x y zs = (ls++[i])++j::rs ∧
      (List.IsInfix (route u v xs) (ls++[i]) ∨ List.IsInfix (route u v xs) (j::rs)) ∧
      PartitionAt I a z' book R i₀ k i₁ x i j y (ls++[i]) (j::rs) := by
  obtain ⟨g,mg,f,m,one,first,last,same⟩ := cut
  obtain ⟨ls,i,j,rs,eq,pre,post⟩ := Cuts.split_once one
  have side := stays (eq ▸ seg : List.IsInfix (route u v xs) ((ls++[i])++j::rs))
    (fun z => f z = true) x pre post same
  have mi : i ∈ ls++[i] := List.mem_append.mpr (.inr (.head _))
  have vi : i ∈ route x y zs := eq.symm ▸ List.mem_append.mpr (.inl mi)
  have vj : j ∈ route x y zs := eq.symm ▸ List.mem_append.mpr (.inr (.head _))
  have opp : ¬ (f i = true ↔ f j = true) := fun e =>
    post j (.head _) (e.symm.trans (pre i mi))
  have nn := Rat.le_of_lt all.scale.pos
  have lc : 2*I.d a x + 20*R < I.d a i + I.d a j := by
    apply Rat.not_le.mp
    intro bad
    have := Cuts.start_span nn pw.limited (route_ends x y zs).1 vi
    have := Cuts.start_span nn pw.limited (route_ends x y zs).1 vj
    exact opp ((first i vi (by grind)).symm.trans (first j vj (by grind)))
  have rc : I.d a i + I.d a j < 2*I.d a y - 20*R := by
    apply Rat.not_le.mp
    intro bad
    have := Cuts.end_span nn pw.limited (route_ends x y zs).2 vi
    have := Cuts.end_span nn pw.limited (route_ends x y zs).2 vj
    exact opp ((last i vi (by grind)).symm.trans (last j vj (by grind)))
  have bound := pw.limited
  rw [eq] at bound
  have back := Strip.backtrack nn bound (u := i) (v := j)
    ((Strip.pairs_join _ _ _).mpr (.inr (.inr ⟨mi,.head _⟩)))
  obtain ⟨lsub,rsub,lord,rord⟩ := Cuts.nested_front nn ord lc rc back f
  obtain ⟨left,right⟩ := Cuts.forced_sides nn bound f pre post
  obtain ⟨k,le,node,past⟩ := all.position mg m i j
  refine ⟨ls,i,j,rs,k,eq,side,⟨ad.start,ad.left,le,?_,?_⟩,?_,⟨node,le,ad.right,?_,?_⟩,?_⟩
  · rw [past]; exact lsub
  · intro z mz
    rw [past]
    exact ⟨(ad.region z (eq.symm ▸ List.mem_append.mpr (.inl mz))).1,left z mz⟩
  · rw [OrderedAt,past]; exact lord
  · rw [past]; exact rsub
  · intro z mz
    rw [past]
    exact ⟨right z mz,(ad.region z (eq.symm ▸ List.mem_append.mpr (.inr mz))).2⟩
  rw [OrderedAt,past]; exact rord

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
