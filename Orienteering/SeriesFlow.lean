import Orienteering.SeriesSwitch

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


def hubAt (x : V) (j₀ : Group V) : V :=
  match j₀.qs with
  | [] => x
  | e::_ => e.1

structure Local (I : Instance V) (A : V → Bool) (anchors : List V) (κ α : Rat)
    (j : Group V) : Prop where
  nonempty : j.qs ≠ []
  terms : ∀ e ∈ j.qs, A e.1 ∧ A e.2 ∧ e.1 ∈ anchors ∧ j.zone.inside e
  diam : ∀ x y, j.zone.allowed x → j.zone.allowed y → 2*I.d x y ≤ κ
  small : (j.qs.length : Rat)*κ ≤ α

omit [DecidableEq V] in
theorem Local.hub (d : Local I A anchors κ α j₀) (x : V) : Hub I j₀.zone (hubAt x j₀) κ := by
  refine ⟨?_,d.diam⟩
  unfold hubAt
  cases eq : j₀.qs with
  | nil => exact False.elim (d.nonempty eq)
  | cons e es =>
    have ok := (d.terms e (eq.symm ▸ List.mem_cons_self)).2.2.2
    exact (Bool.and_eq_true _ _ |>.mp ok).1

theorem Local.finish (d : Local I A anchors κ α j₀)
    (u : Paired j₀.qs ts ∧ j₀.zone.Legal (arcs ts) ∧ Under I fs j₀ (amount j₀) ts) :
    End I A anchors fs amount j₀ ts := by
  refine ⟨⟨?_⟩,u.1,u.2.2⟩
  intro v m
  have a : v.src ∈ j₀.qs.map Prod.fst := u.1.froms ▸ List.mem_map.mpr ⟨v,m,rfl⟩
  have b := u.1.tos.subset (List.mem_map.mpr ⟨v,m,rfl⟩)
  obtain ⟨e,me,eq⟩ := List.mem_map.mp a
  obtain ⟨f,mf,eq'⟩ := List.mem_map.mp b
  obtain ⟨s,_,anchor,ok⟩ := d.terms _ me
  obtain ⟨_,t,_,legal⟩ := d.terms _ mf
  have start := (Bool.and_eq_true _ _ |>.mp ok).1
  have stop := (Bool.and_eq_true _ _ |>.mp legal).2
  rw [eq] at s anchor start
  rw [eq'] at t stop
  exact ⟨s,t,anchor,start,stop,(u.1.paths _ m).1,
    fun _ a => u.2.1 _ (List.mem_flatMap.mpr ⟨v,m,a⟩)⟩

def flowMoves (I : Instance V) (A : V → Bool) (x : V) (l r limit : Rat) (n p₀ : Nat)
    (jobs : List (Group V)) :=
  shift (hubAt x) (Batch.solveGroup I A l limit n p₀) (Batch.solveGroup I A r limit n p₀) jobs

def flowEdges (I : Instance V) (A : V → Bool) (lam limit : Rat) (n p₀ : Nat)
    (jobs : List (Group V)) :=
  Batch.allArcs jobs (Batch.solveGroup I A lam limit n p₀)

theorem flows (g : Mix.Grid I A x l r η limit m js) (pp : 0 < p₀)
    (loc : ∀ j ∈ jobs, Local I A anchors κ α j) (comp : Batch.applies jobs walks n) :
    let fs := (run I A l).periods
    let gs := (run I A r).periods
    let price := quoteAt I fs gs p₀ η walks
    let a := flowEdges I A l limit n p₀ jobs
    let b := flowEdges I A r limit n p₀ jobs
    Panel I A anchors fs price jobs 0 a ∧ Panel I A anchors fs price jobs 0 b ∧
    Through (Both I A κ (Panel I A anchors fs price jobs α))
      (flowMoves I A x l r limit n p₀ jobs) a b := by
  let amount := quoteAt I (run I A l).periods (run I A r).periods p₀ η walks
  have ends (j) (m : j ∈ jobs) :=
    under_both (walks := walks) (j₀ := j) g pp (comp j m).1 (comp j m).2
  have h := (record I A g.sides.1).1
  have low (j) (m : j ∈ jobs) := (loc j m).finish (amount := amount) (ends j m).1
  have high (j) (m : j ∈ jobs) := (loc j m).finish (amount := amount) (ends j m).2
  exact ⟨end_panel low h,end_panel high h,shift_spec h g.fixed low high
    (fun j m => ⟨(loc j m).hub _,(loc j m).small⟩)⟩


end Series

end Restricted

end Orienteering.Growth.Completion
