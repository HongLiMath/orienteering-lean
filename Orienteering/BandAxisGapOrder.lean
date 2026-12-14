import Orienteering.BandAxisBisect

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
theorem skips_first (tr : Trail x z fs) (ne : fs ≠ []) (nd : (chain x (fs++gs)).Nodup)
    (mv : v ∈ chain z gs) : v ≠ x := by
  cases tr with
  | nil => contradiction
  | @cons w x z es tr =>
    intro eq
    subst v
    exact (List.nodup_cons.mp nd).1 ((chain_right tr gs).subset mv)

omit [DecidableEq V] in
theorem starts_before (m : v ∈ chain x es) : Precedes (chain x es) x v := by
  rcases List.mem_cons.mp m with rfl|m
  · exact .inl rfl
  exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩)))

theorem Sequence.steps_before (s : Sequence c I a g x y es ps ds n) :
    ∀ e ∈ gaps ps, Precedes (chain x es) e.1 e.2 := by
  induction s with
  | done => simp [gaps]
  | @gap x z y fs gs ps ds n tr _ _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact (starts_before (Carve.Band.last_mem tr)).left gs
    exact (ih _ m).right tr
  | win w _ _ ih => exact fun e m => (ih _ m).right w.fixed.path

theorem Sequence.has_gap (s : Sequence c I a g x y es ps ds n) (m : e ∈ gaps ps) : es ≠ [] := by
  cases s with
  | done => simp [gaps] at m
  | gap _ ne _ => simp [ne]
  | win h => simp [h.nonempty]

theorem Sequence.gap_pairs (s : Sequence c I a g x y es ps ds n) (nd : (chain x es).Nodup) :
    (gaps ps).Pairwise (fun e f => e.2 ≠ y ∧ f.1 ≠ x ∧ Precedes (chain x es) e.2 f.1) := by
  induction s with
  | done => exact .nil
  | @gap x z y fs gs ps ds n tr ne tail ih =>
    have sub := chain_right tr gs
    have nd' := nd.sublist sub
    rw [gaps,List.pairwise_cons]
    constructor
    · intro f m
      have away := skips_first tr ne nd (tail.ends _ m).1
      have back : y ≠ z := by
        apply skips_first (gs := []) tail.path.1 (tail.has_gap m)
        · rwa [List.append_nil]
        exact .head _
      exact ⟨Ne.symm back,away,(starts_before (tail.ends _ m).1).right tr⟩
    apply (ih nd').imp_of_mem
    intro e f _ mf h
    exact ⟨h.1,skips_first tr ne nd (tail.ends f mf).1,h.2.2.right tr⟩
  | @win x z y h qs fs gs ps ds M n w _ tail ih =>
    apply (ih (nd.sublist (chain_right w.fixed.path gs))).imp_of_mem
    intro e f _ mf h
    exact ⟨h.1,skips_first w.fixed.path w.nonempty nd (tail.ends f mf).1,h.2.2.right w.fixed.path⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
