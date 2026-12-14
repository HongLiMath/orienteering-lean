import Orienteering.MixIncident

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

open Classical
noncomputable section
variable {ac cs cold rest : Cells V} {J : Region V → Prop} {anchors : List V}
  {ε : Rat} {K Y : Region V} {g : Wood V} {n : Nat}


/-- Keep only pieces of inactive cells disjoint from H. A cell
meeting H has a representative among the counted active cells. -/
def untouched (H : Pairs V) (q : State V) (D : Region V) :=
  ∀ ⦃v⦄, D v → ¬ hits (onPath H) (q.cell v)

def separate (H : Pairs V) (q : State V) (rest : Cells V) :=
  rest.filter fun D => decide (untouched H q D)

def classes (w : Wood V) (q : State V) (H : Pairs V) (anchors : List V) (F : Region V)
    (cold : Cells V) := (counted q H anchors F).map (liftCell w) ++ cold

omit [DecidableEq V] in
theorem Groups.narrow (r : Groups H q w) (out : ¬ hits (onPath H) (q.cell i))
    (same : w.name i = w.name j) : q.rep i = q.rep j := by
  let c := fun v => if q.rep v = q.rep i then i else j
  have h : Respects H q c := by
    refine ⟨fun _ _ eq => by simp only [c,eq],?_⟩
    intro e m
    have a : q.rep e.1 ≠ q.rep i := fun eq => out ⟨_,⟨e,m,.inl rfl⟩,eq⟩
    have b : q.rep e.2 ≠ q.rep i := fun eq => out ⟨_,⟨e,m,.inr rfl⟩,eq⟩
    simp [c,a,b]
  have eq := r.2 c h same
  by_cases k : q.rep j = q.rep i
  · exact k.symm
  simp [c,k] at eq
  exact congrArg q.rep eq

omit [DecidableEq V] in
theorem narrow_cold (m : D ∈ separate H q rest) :
    D ∈ rest ∧ untouched H q D ∧ ¬ hits (onPath H) D := by
  obtain ⟨mem,a⟩ := List.mem_filter.mp m
  have h := of_decide_eq_true a
  refine ⟨mem,h,?_⟩
  rintro ⟨v,hv,dv⟩
  exact h dv ⟨v,hv,rfl⟩

theorem active_class (m : D ∈ (counted q H anchors F).map (liftCell w))
    (r : Groups H q w) : ∃ z, q.cell z ∈ groups q F true ∧ D = w.part z := by
  obtain ⟨C,mc,rfl⟩ := List.mem_map.mp m
  have active := (List.mem_filter.mp mc).1
  obtain ⟨v,_,_,_,rfl⟩ := in_groups.mp active
  refine ⟨v,active,?_⟩
  funext u
  apply propext
  constructor
  · rintro ⟨a,eq,v⟩
    exact v.trans (r.1.1 eq)
  exact fun eq => ⟨_,rfl,eq⟩

theorem disjoint (r : Groups H q w) (p : Split J q F rest)
    (m : D ∈ separate H q rest) (n : C ∈ (counted q H anchors F).map (liftCell w)) :
    Away D C := by
  obtain ⟨z,mz,rfl⟩ := active_class n r
  obtain ⟨md,h,_⟩ := narrow_cold m
  have ne := (List.nodup_append.mp p.distinct).2.2 _ mz _ md
  intro v dv eq
  exact p.apart (List.mem_append.mpr (.inl mz)) (List.mem_append.mpr (.inr md)) ne
    (r.narrow (h dv) eq) dv

theorem classes_apart (r : Groups H q w) (p : Split J q F rest) (anchors : List V) :
    Apart (classes w q H anchors F (separate H q rest)) := by
  intro B C mb mc ne v bv cv
  rcases List.mem_append.mp mb with b | b <;> rcases List.mem_append.mp mc with c | c
  · obtain ⟨i,_,rfl⟩ := active_class b r
    obtain ⟨j,_,rfl⟩ := active_class c r
    have eq : w.name i = w.name j := (Eq.symm bv).trans cv
    exact ne (by funext u; simp only [Wood.part,eq])
  · exact disjoint r p c b cv bv
  · exact disjoint r p b c bv cv
  exact p.apart (List.mem_append.mpr (.inr (narrow_cold b).1))
    (List.mem_append.mpr (.inr (narrow_cold c).1)) ne bv cv

end

end Mix

end Orienteering.Growth.Completion
