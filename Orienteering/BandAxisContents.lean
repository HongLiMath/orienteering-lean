import Orienteering.BandAxisWindows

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

open Carve
variable {pieces : List (List (Trip V))} {k : Nat} {T E : List (Trip V)}
  {clusters : List (List V)} {ds : Pairs V} {r : Rat} {plan₀ : Carve.Plan V}

variable {ps : List (Part V)} {bs : Pairs V} {o : List V}

theorem Windows.contents (h : Windows c I a x y g vs bs ps es n) :
    roots ps ⊆ vs ∧ (∀ e ∈ reversals ps, e.1 ∈ vs ∧ e.2 ∈ vs) ∧
    (∀ e ∈ links ps, e.1 ∈ centres ps ∧ e.2 ∈ vs) ∧
    (∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs ∧ ClosePair I g (centres ps) e) := by
  induction h with
  | stop => simp [roots,reversals,links]
  | gap _ _ ih => exact ih
  | @win z ps h qs es ds l M R st sub _ _ _ dev _ _ _ _ ih =>
    obtain ⟨pins,pairs,tr,near⟩ := ih
    have inList := List.Subset.trans st.pins sub
    refine ⟨?_,?_,?_,?_⟩
    · intro z m
      exact (List.mem_append.mp m).elim (fun m => inList m) (fun m => pins m)
    · intro e m
      rcases List.mem_append.mp m with m|m
      · exact ⟨sub (dev _ m).1,sub (dev _ m).2⟩
      exact pairs e m
    · intro e m
      rcases List.mem_append.mp m with m|m
      · have e₂ := (Carve.Plan.endpoints (b := h) inList
          (List.mem_append.mpr (.inr m))).2
        exact ⟨List.mem_append.mpr (.inl (st.froms _ m)),e₂⟩
      obtain ⟨l,r⟩ := tr _ m
      exact ⟨List.mem_append.mpr (.inr l),r⟩
    intro e m
    rcases List.mem_append.mp m with m|m
    · have ⟨l,r⟩ := member_arc st.path m
      obtain ⟨u,mu,d⟩ := st.near _ m
      exact ⟨sub l,sub r,u,List.mem_append.mpr (.inl mu),d⟩
    obtain ⟨l,r,u,mu,d⟩ := near _ m
    exact ⟨l,r,u,List.mem_append.mpr (.inr mu),d⟩

theorem Windows.bound (h : Windows c I a x y g vs bs ps es n) :
    (centres ps).length ≤ n ∧ (roots ps).length ≤ 3*n ∧ ∀ p ∈ ps, Search.Short n p := by
  induction h with
  | stop => simp [roots,centres]
  | gap _ _ ih =>
    exact ⟨ih.1,ih.2.1,List.forall_mem_cons.mpr ⟨trivial,ih.2.2⟩⟩
  | win st _ _ _ count _ _ _ _ _ ih =>
    obtain ⟨cnt,len,each⟩ := ih
    have b := st.bound
    have sm := st.size
    have pins := pins_size _ b sm
    simp only [centres,roots,List.length_append,List.forall_mem_cons,Search.Short]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro p m
    have k := each p m
    cases p <;> simp only [Search.Short] at k ⊢ <;> first | trivial | omega

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
