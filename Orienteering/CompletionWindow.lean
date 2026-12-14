import Orienteering.CompletionClaim

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Window
open Batch Reserve
variable {jobs : List (Group V)} {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}
  {links zs : List (V × V)} {a l r u : V} {t g k rad D : Rat} {p B : Nat}
  {Z points : List V} {base : V → Bool} {rings : List (Ring V)}

open Growth.Completion
variable {rows : V → List (Prune.Atom V)} {h : Choice V}


/-- Only the tails of transition edges need to be reserved in addition
to the group terminals. They can be included in Z at the start. -/
theorem flow_free (I : Instance V) (fs : List (Frame V)) (q : Growth.State V)
    (margin : Margin I jobs walks Z R) (term : Terminals A jobs links Z)
    (pinned : ∀ e ∈ links, e.1 ∈ Z) (ok : good jobs sol) :
    let h := viaFlow I fs jobs links sol
    Exceptions q (h.trips.map Trip.src) [] h.claims := by
  have c := valid_flow I fs term ok
  dsimp only
  rintro b m ⟨v,mv,bv⟩
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp mv
  apply False.elim
  apply (c.seen b m).2 a.src _ bv
  rcases List.mem_append.mp k with first | last
  · obtain ⟨j,mj,ma⟩ := List.mem_flatMap.mp first
    have src : a.src ∈ (sol j).map Trip.src := List.mem_map.mpr ⟨a,ma,rfl⟩
    rw [(ok j mj).1.froms] at src
    obtain ⟨e,me,eq⟩ := List.mem_map.mp src
    exact eq ▸ (margin.terminals j mj e me).1
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp last
  exact pinned e me

theorem earned_early (ok : ValidRings I A lam t g k rad base rings)
    (m : b ∈ earned (run I A lam).periods (allSides rings)) :
    Divides (sample I A lam t) b := by
  obtain ⟨z,mz,yes⟩ := List.any_eq_true.mp (List.mem_filter.mp m).2
  have cert := ok.parts z mz
  obtain ⟨e,me,sep⟩ := actual_crossing (b := b) (es := z.trip.arcs) (of_decide_eq_true yes)
  obtain ⟨u,v⟩ := cert.2.1.inside e me
  exact ⟨_,_,inside_merged cert.1.listed cert.1.early u v,sep⟩

theorem ring_exceptions (margin : Margin I jobs walks Z R) (term : Terminals A jobs links Z)
    (pinned : ∀ e ∈ links, e.1 ∈ Z)
    (ok : ValidRings I A lam t g k rad base rings)
    (seen : avoidMarks Z (run I A lam).periods rings) :
    let h := viaRings (run I A lam).periods jobs links rings
    Exceptions (sample I A lam t) (h.trips.map Trip.src) (rings.map Ring.root) h.claims := by
  have c := valid_rings term ok seen
  dsimp only
  rintro b m ⟨v,mv,bv⟩
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mv
  refine ⟨earned_early ok m,?_⟩
  rcases List.mem_append.mp ma with first | last
  · obtain ⟨e,me,rfl⟩ := List.mem_map.mp first
    apply False.elim
    apply (c.seen b m).2 e.1 _ bv
    rcases List.mem_append.mp me with group | trans
    · obtain ⟨j,mj,k⟩ := List.mem_flatMap.mp group
      exact (margin.terminals j mj e k).1
    exact pinned e trans
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp last
  exact ⟨z.root,List.mem_map.mpr ⟨z,mz,rfl⟩,bv⟩

def survivors (I : Instance V) (A : V → Bool) (lam : Rat) (h : Choice V) :=
  Completion.keep I h.steps (run I A lam).periods

def forest (I : Instance V) (A : V → Bool) (lam : Rat) (h : Choice V) :=
  Completion.real I h.steps (run I A lam).periods (survivors I A lam h)

theorem forest_bound (pos : 0 ≤ lam) (tp : 0 ≤ t) (fixed : A x = true)
    (ledger : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (ok : Correct A (run I A lam).periods Z jobs links h)
    {E : List V} (exc : Exceptions (sample I A lam t) (h.trips.map Trip.src) E h.claims)
    (y : V) (vs : List V) (incl : ∀ z, A z = true → z ∈ route x y vs) :
    Growth.cost I (forest I A lam h) + h.refund ≤ length I x y vs +
      2*lam*(value I (survivors I A lam h) - reward I x y vs) -
      Prune.Path.slack I.d (I.vertices.flatMap rows) x y vs + 2*((E.length : Rat)*t) := by
  have paths := anchored I ok.trails
  have p := pruned (record I A pos).1 h.steps
  have cmp := Completion.comparison ledger p fixed (Growth.connected I pos fixed) paths y vs incl
  have pay := refund_le pos tp ok.once (fun b m => (ok.seen b m).1) exc
  unfold forest survivors Choice.refund
  unfold Choice.steps at *
  grind


end Window

end Orienteering.Discount
