import Orienteering.BandAxisSingleton

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


omit [DecidableEq V] in
theorem AtBoundary.restrict (h : AtBoundary I a γ vs u) (sub : List.IsInfix us vs) :
    AtBoundary I a γ us u :=
  ⟨fun _ k => h.1 _ (Precedes.lift k sub),fun _ k => h.2 _ (Precedes.lift k sub)⟩

omit [DecidableEq V] in
theorem Exterior.restrict (h : Exterior I a γ vs ds) (sub : List.IsInfix us vs)
    (localEdge : ∀ u ∈ us, ∀ v, (u,v) ∈ ds → (u,v) ∈ ds₁) :
    Exterior I a γ us ds₁ := by
  intro u v pair free
  have k := h u v (pair.trans sub) (fun e => free (localEdge u (pair.subset (.head _)) v e))
  exact ⟨k.1.restrict sub,k.2.restrict sub⟩

theorem Exterior.divide (h : Exterior I a γ (chain x fs ++ chain v gs) ds)
    (nd : (chain x fs ++ chain v gs).Nodup)
    (l : Sequence c I a g x u fs ps₁ ds₁ n₁)
    (r : Sequence c I a g v y gs ps₂ ds₂ n₂)
    (eq : ds = ds₁ ++ ds₂) :
    Exterior I a γ (chain x fs) ds₁ ∧ Exterior I a γ (chain v gs) ds₂ := by
  have dis := (List.nodup_append.mp nd).2.2
  rw [eq] at h
  refine ⟨h.restrict List.infix_append_left ?_,h.restrict List.infix_append_right ?_⟩
  · intro z mz w mem
    rcases List.mem_append.mp mem with m|m
    · exact m
    have p := (member_arc r.path.1 (r.path.2.2.subset m)).1
    exact False.elim (dis z mz z p rfl)
  intro z mz w mem
  rcases List.mem_append.mp mem with m|m
  · have p := (member_arc l.path.1 (l.path.2.2.subset m)).1
    exact False.elim (dis z p z mz rfl)
  exact m

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
