import Orienteering.HybridTree

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}


namespace Wood
variable {f r : Wood V} {es : Pairs V}

theorem scan_unites (I : Instance V) (es : Pairs V) (e : f.name i = f.name j) :
    (scan I f es).name i = (scan I f es).name j := by
  induction es generalizing f with
  | nil => exact e
  | cons b es ih => exact ih ((same I f b.1 b.2 _ _).mpr (.inl e))

theorem scan_covers (I : Instance V) (f : Wood V) (e : (i,j) ∈ es) :
    (scan I f es).name i = (scan I f es).name j := by
  induction es generalizing f with
  | nil => contradiction
  | cons b es ih =>
    obtain ⟨u,v⟩ := b
    rcases List.mem_cons.mp e with e | m
    · cases e
      exact scan_unites I es ((same I f i j i j).mpr (.inr (.inl ⟨rfl,rfl⟩)))
    exact ih _ m

omit [DecidableEq V] in
theorem monochrome (a : Valid f) (h : V → V)
    (agree : ∀ ⦃u v⦄, f.graph.edge u v → h u = h v)
    (e : f.name i = f.name j) : h i = h j := by
  by_cases eq : h i = h j
  · exact eq
  obtain ⟨u,v,⟨_,_,hu,hv,edge⟩,_⟩ := a.connected j (fun z => h z = h i)
    i j trivial e trivial rfl rfl (Ne.symm eq)
  exact (hv ((agree edge).symm.trans hu)).elim

/-- Completing a refinement of the target partition yields exactly the
target partition, independently of representative names. -/
theorem scan_recovers (a : Valid f) (b : Valid r) (I : Instance V)
    (refines : ∀ ⦃u v⦄, f.name u = f.name v → r.name u = r.name v) :
    (scan I f r.links).name i = (scan I f r.links).name j ↔ r.name i = r.name j := by
  constructor
  · apply monochrome (a.scan I r.links)
    intro u v edge
    rcases origins edge with old | e | e
    · exact refines (a.internal old)
    · exact b.internal (.inl e)
    exact b.internal (.inr e)
  · apply monochrome b
    intro u v edge
    rcases edge with e | e
    · exact scan_covers _ _ e
    exact (scan_covers _ _ e).symm

theorem scan_length (I : Instance V) (f : Wood V) (es : Pairs V) :
    (scan I f es).links.length ≤ f.links.length + es.length := by
  induction es generalizing f with
  | nil => simp [scan]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    specialize ih (add I f u v)
    rw [scan,List.length_cons]
    exact Nat.le_trans ih (by unfold add; split <;> simp <;> omega)

end Wood

/-- A prefix of the actual record, including all events at t. -/
def initialPart (I : Instance V) (s : State V) (t : Rat) : Nat → List (Frame V)
  | 0 => []
  | n+1 =>
    match next I s with
    | none => []
    | some o =>
      if o.1 ≤ t then ⟨s,o⟩ :: initialPart I (step I s o) (t-o.1) n else []

def frames (I : Instance V) (A : V → Bool) (lam t : Rat) :=
  initialPart I (start I A lam) t (3*I.vertices.length)

theorem initial_segment (I : Instance V) (s : State V) (t : Rat) (n : Nat) :
    ∃ rest, (simulate I s n).periods = initialPart I s t n ++ rest := by
  induction n generalizing s t with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    rw [simulate,initialPart]
    cases e : next I s with
    | none => exact ⟨[],rfl⟩
    | some o =>
      by_cases le : o.1 ≤ t
      · obtain ⟨bs,eq⟩ := ih (step I s o) (t-o.1)
        exact ⟨bs,by simp [le,eq]⟩
      exact ⟨(simulate I s (n+1)).periods,by simp [le,simulate,e]⟩

theorem initial_order (I : Instance V) (s : State V) (n : Nat) (le : t ≤ u) :
    ∃ rest, initialPart I s u n = initialPart I s t n ++ rest := by
  induction n generalizing s t u with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    rw [initialPart,initialPart]
    cases e : next I s with
    | none => exact ⟨[],rfl⟩
    | some o =>
      by_cases l : o.1 ≤ t
      · have h : o.1 ≤ u := Rat.le_trans l le
        obtain ⟨bs,eq⟩ := ih (step I s o) (show t-o.1 ≤ u-o.1 by grind)
        exact ⟨bs,by simp [l,h,eq]⟩
      exact ⟨initialPart I s u (n+1),by simp [l,initialPart,e]⟩

theorem initial_history (h : History I A lam fs s) (t : Rat) (n : Nat) :
    ∃ q, History I A lam (fs ++ initialPart I s t n) q ∧
      q.rep = (probe I s t n).rep ∧ q.live = (probe I s t n).live := by
  induction n generalizing fs s t with
  | zero => exact ⟨s,by simpa [initialPart] using h,rfl,rfl⟩
  | succ n ih =>
    rw [probe,initialPart]
    cases e : next I s with
    | none => exact ⟨s,by simpa using h,rfl,rfl⟩
    | some o =>
      by_cases le : o.1 ≤ t
      · obtain ⟨q,his,rep,live⟩ := ih (.event h e) (t-o.1)
        simp only [if_pos le]
        exact ⟨q,by simpa using his,rep,live⟩
      exact ⟨s,by simpa [le] using h,by simp [le,State.advance],by simp [le,State.advance]⟩

end Orienteering.Growth.Param
