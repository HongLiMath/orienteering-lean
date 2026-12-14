import Orienteering.RestrictedDomain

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

open Classical Virtual
noncomputable section


theorem root_rate (a : Sound I A s) (fixed : A x = true) (t : Rat) :
    period s t (onChain full x) = t := by
  rw [chain_rate a t (F := full) (v := x) trivial]
  have hit : ∃ D ∈ groups s full true, D x ∧ Prune.Sub D full :=
    ⟨_,live_cell a trivial fixed,rfl,fun _ _ => trivial⟩
  rw [chainUnit,if_pos hit]
  exact Rat.one_mul _

theorem common_time (a : Sound I A s) (fixed : A x = true) (xx : X x) (pos : 0 ≤ t) :
    period s t (surrounds X) ≤ t := by
  refine Rat.le_trans (b := period s t (onChain full x)) ?_ (by rw [root_rate a fixed]; exact Rat.le_refl)
  apply compare_sum
  intro r _
  have nn : 0 ≤ s.increase t r := by unfold State.increase; split <;> grind
  apply Rat.mul_le_mul_of_nonneg_right _ nn
  unfold surrounds weightOf onChain
  split
  · next sub =>
    rw [if_pos (show Prune.Sub (s.cell r) full ∧ s.cell r x from ⟨fun _ _ => trivial,sub xx⟩)]
    exact Rat.le_refl
  split <;> grind

theorem during (h : History I A lam fs s) (dom : Domain A q H X B) (bl : Block fs s B)
    (span : ∀ z, s.rep z = s.rep x)
    (trace : Blocks (guarded h.hierarchy H) (finish I H fs).graph B (members xs))
    (stable : Stable (guarded h.hierarchy H) (finish I H fs).graph (members xs)) :
    During I A H fs xs x :=
  ⟨fun _ a => trace.root (fun _ r => h.safe a r.1) (dom.fixed a),
    fun _ m => trace.root (fun _ r d => r.2 ⟨_,m,d⟩) (dom.used m),
    fun _ c => trace.connected (intersection I (tree h H span) (contains h bl dom.used) c),
    fun _ r no leaf => (stable ⟨r,no⟩ leaf).elim⟩

theorem forest_price (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (dom : Domain A q H X (members xs)) (bl : Block fs s (members xs))
    (fixed : A x = true) (span : ∀ z, s.rep z = s.rep x) (paths : Anchored I A H anchors) :
    let F := clip I H fs xs
    cost I (real I H fs F) + 2*time fs + 2*prices fs (unit H anchors) ≤
      2*priceOn I rows (members F) := by
  obtain ⟨tr,stable⟩ := clip_spec h H xs
  have p := during h dom bl span tr stable
  have aux := Completion.integrate (g := fun D => Path.count D (real I H fs (clip I H fs xs)))
    (a := unit H anchors) (b := met (members (clip I H fs xs))) fs (fun d m => by
      have ub := marked_rate h p fixed span paths m (p.pins fixed) full
      rw [root_rate (h.snapshot m).sound fixed] at ub
      exact ub)
  rw [h.price_length (fun e me => (real_edges e me).2.2),l.met_eq] at aux
  exact aux

theorem ordinary (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (dom : Domain A q H (vertices x y zs) (members xs)) (bl : Block fs s (members xs))
    (fixed : A x = true) (span : ∀ z, s.rep z = s.rep x) (paths : Anchored I A H anchors)
    (incl : ∀ z, A z = true → z ∈ route x y zs) :
    let F := clip I H fs xs
    cost I (real I H fs F) + 2*prices fs (unit H anchors) ≤ length I x y zs +
      2*lam*(value I F - reward I x y zs) - slack I.d (I.vertices.flatMap rows) x y zs := by
  let X := vertices x y zs
  have xx : X x := .head _
  have spec := l.comparison h x y zs (List.nil_sublist _)
  have ends := l.endpoints h (D := X) (x := x) (y := y) xx
    (.tail _ (List.mem_append.mpr (.inr (.head _))))
  have timing := spec.endpoints_paid ends
  have equation := spec.spec.1
  have trace := (clip_spec h H xs).1
  have deg := forest_price h l dom bl fixed span paths
  have alloc := guarded_allocation _ H (l.allocation h (X := X) incl)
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
  rw [Strip.same_value,Strip.actual,Rat.mul_assoc 2 lam]
  grind


end

end Restricted

end Orienteering.Growth.Completion
