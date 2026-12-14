import Orienteering.SeriesReserveBridge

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

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}


/-- Ordinary solutions on either side of the change must both
be priced at the left multiplier. Use the allocation at that
multiplier and the actual tree and prices on the chosen side. -/
theorem ordinary_cost (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (dom : Domain A q H (vertices x y zs) (members xs)) (bl : Block fs s (members xs))
    (fixed : A x = true) (span : ∀ z, s.rep z = s.rep x) (paths : Anchored I A H anchors)
    (allocation : Allocation I h.hierarchy (vertices x y zs) rows μ err) :
    let F := clip I H fs xs
    cost I (real I H fs F) + 2*prices fs (unit H anchors) ≤ length I x y zs +
      2*μ*(value I F - reward I x y zs) - slack I.d (I.vertices.flatMap rows) x y zs +
        2*((I.vertices.length : Rat)*err) := by
  let X := vertices x y zs
  have xx : X x := .head _
  have spec := l.comparison h x y zs (List.nil_sublist _)
  have ends := l.endpoints h (D := X) (x := x) (y := y) xx
    (.tail _ (List.mem_append.mpr (.inr (.head _))))
  have timing := spec.endpoints_paid ends
  have equation := spec.spec.1
  have trace := (clip_spec h H xs).1
  have deg := forest_price h l dom bl fixed span paths
  have alloc := guarded_allocation _ H allocation
  have sub : Prune.Sub X (members xs) := fun _ a => dom.contains (.inl a)
  have safe : Safe (guarded h.hierarchy H) x := fun _ r => h.safe fixed r.1
  have pay := ordinary_payment (F := members (clip I H fs xs)) (local_allocation alloc bl sub safe xx) (by
    intro w
    by_cases hit : members (clip I H fs xs) w
    · exact .inl hit
    by_cases b : members xs w
    · exact .inr (.inl (trace.cover b hit))
    exact .inr (.inr ⟨if_neg b,fun a => b (sub a)⟩))
  have cmp := local_diff alloc bl sub xx trace.sub
  dsimp only [X] at equation timing pay deg cmp ⊢
  unfold members at pay deg cmp
  rw [Strip.same_value,Strip.actual,Rat.mul_assoc 2 μ]
  grind

def plain (I : Instance V) (b : Plan V) (fs : List (Frame V)) (xs : List V) :=
  b.entry I fs (clip I b.H fs xs)

def ordinaryList (I : Instance V) (A : V → Bool) (b : Plan V) (lam : Rat) :=
  let f := run I A lam
  (blockList I f.periods f.last).map fun p => plain I b f.periods (inBlock I p)

theorem ordinary_size (I : Instance V) (A : V → Bool) (b : Plan V) (pos : 0 ≤ lam) :
    (ordinaryList I A b lam).length ≤ blockBound I.vertices.length ∧
    ∀ e ∈ ordinaryList I A b lam, e.credit ≤ value I (e.emit ++ [b.y]) := by
  constructor
  · rw [ordinaryList,List.length_map]
    exact bound_blocks (record I A pos).1
  intro e m
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  exact Plan.valid ..

theorem plain_spec (a : Return.Allowed I A lam μ err fs s rows (vertices b.x b.y zs) ps)
    (dom : Domain A q b.H (vertices b.x b.y zs) (members xs)) (bl : Block fs s (members xs))
    (suit : Priced I A b β W L R) (span : ∀ z, s.rep z = s.rep b.x)
    (paths : Anchored I A b.H anchors) :
    let e := plain I b fs xs
    e.credit = value I (clip I b.H fs xs) ∧
    e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
      4*μ*(e.credit - reward I b.x b.y zs) - 2*slack I.d (I.vertices.flatMap rows) b.x b.y zs +
      W + total L b.gaps + total R b.gaps - Loops.saving I fs anchors b.H +
      4*((I.vertices.length : Rat)*err) := by
  have alloc : Allocation I a.hist.hierarchy (vertices b.x b.y zs) rows μ err :=
    ⟨a.alloc.error,a.alloc.owner,a.alloc.cap,fun _ d => a.alloc.rule (.inl d)⟩
  have c := ordinary_cost a.hist a.ledger dom bl suit.fixed span paths alloc
  let xs' := clip I b.H fs xs
  obtain ⟨tr,stable⟩ := clip_spec a.hist b.H xs
  have mid := during a.hist dom bl span tr stable
  have supports : Gap.Spans (finish I b.H fs).graph xs' (b.H ++ real I b.H fs xs') :=
    ⟨mid.pres _ (tree a.hist b.H span).spanning,fun _ h _ j e => Window.all_edges h j e⟩
  obtain ⟨credit,le⟩ := suit.price mid.pins supports
  unfold members at credit
  rw [← Strip.same_value] at credit
  dsimp only [plain,Plan.entry,xs'] at *
  rw [credit]
  refine ⟨rfl,?_⟩
  unfold Plan.change at le
  unfold Loops.saving
  grind


end Series

end Restricted

end Orienteering.Growth.Completion
