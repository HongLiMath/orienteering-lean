import Orienteering.BandAxisWindow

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

/- Gather samples independently for each listed center. The coarse
sample bound has no dependence on the fine mesh. -/
omit [DecidableEq V] in
theorem gather (I : Instance V) {k' : Nat} (us : List V)
    (each : ∀ z ∈ us, ∃ S P : List V, S.length ≤ k+1 ∧ P.length ≤ k'+1 ∧
      S ⊆ vs ∧ P ⊆ vs ∧ Cuts.Chains I t S ∧
      (∀ r ∈ S, Cuts.Nearby I rad P r) ∧
      ∀ r ∈ vs, I.d z r ≤ W → Cuts.Nearby I t S r) :
    ∃ S P : List V, S.length ≤ us.length*(k+1) ∧ P.length ≤ us.length*(k'+1) ∧
      S ⊆ vs ∧ P ⊆ vs ∧ (∀ r ∈ S, Cuts.Nearby I rad P r) ∧
      ∀ z ∈ us, ∃ Z : List V, Z ⊆ S ∧ Cuts.Chains I t Z ∧
        ∀ r ∈ vs, I.d z r ≤ W → Cuts.Nearby I t Z r := by
  induction us with
  | nil => exact ⟨[],[],by simp⟩
  | cons z us ih =>
    obtain ⟨⟨S,P,s,p,inside,pins,ch,coarse,fine⟩,others⟩ := List.forall_mem_cons.mp each
    obtain ⟨S',P',s',p',inside',pins',coarse',fine'⟩ := ih others
    refine ⟨S++S',P++P',?_,?_,?_,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    · exact fun _ m => (List.mem_append.mp m).elim (fun h => inside h) (fun h => inside' h)
    · exact fun _ m => (List.mem_append.mp m).elim (fun h => pins h) (fun h => pins' h)
    · intro r m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨w,mw,d⟩ := coarse _ m
        exact ⟨_,List.mem_append.mpr (.inl mw),d⟩
      obtain ⟨w,mw,d⟩ := coarse' _ m
      exact ⟨_,List.mem_append.mpr (.inr mw),d⟩
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨S,fun _ j => List.mem_append.mpr (.inl j),ch,fine⟩
    obtain ⟨ls,sub,ch',f⟩ := fine' u m
    exact ⟨ls,fun _ j => List.mem_append.mpr (.inr (sub j)),ch',f⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
