import Orienteering.BandPrefixTrace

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

namespace Virtual
variable {H' : Pairs V} {u : V} {X : Region V} {c δ δ' a d e : Rat}


/-- Inserting a vertex retains the entire next pruned set at the
promoted stage. We use the inclusion before summing rewards. -/
theorem retained_subset (hist : History I A lam fs s)
    (fixed : A z = true) (span : ∀ w, s.rep w = s.rep z)
    (loss : Lost (guarded hist.hierarchy H') (finish I H fs).graph (finish I H' fs).graph u v) :
    keep I H' fs ⊆ promoted I H H' fs := by
  have r := pruned hist H'
  have a := (promoted_spec hist H H').1
  have safe : Safe (guarded hist.hierarchy H') z := fun _ d => hist.safe fixed d.1
  have k := transfer loss a trivial safe (tree hist H' span).spanning
  have inc := k.preserve (fun _ _ => trivial) (r.fixed fixed) safe
    (r.connected span) r.stable (fun _ _ _ _ m => m)
  exact fun {_} m => inc m

theorem Insert.upper_subset (p : Insert I A H H' x y)
    (h : History I A lam fs s) (fixed : A z) (span : ∀ w, s.rep w = s.rep z) :
    keep I H' fs ⊆ promoted I H H' fs := by
  have sub (w : V) (m : onPath H w) : onPath H' w ∨ A w = true :=
    ((p.pins w).mpr (.inl (.inr m))).symm
  by_cases same : (seed I H).name x = (seed I H).name y
  · have hh := p.eq
    rw [Wood.add,if_pos same] at hh
    refine retained_subset (u:=x) (v:=x) h fixed span ?_
    intro D r i j m
    have off : ¬ hits (onPath H) D := by
      rintro ⟨w,k,d⟩
      exact (sub w k).elim (fun e => r.2 ⟨w,e,d⟩)
        (fun e => h.safe e r.1 d)
    rw [outside off m,outside (show ¬ hits (onPath H') D from r.2) m,hh.scan I (links fs)]
    exact ⟨id,fun a => .inl a⟩
  have closed : ∀ e ∈ H, s.rep e.1 = s.rep e.2 :=
    fun e _ => (span e.1).trans (span e.2).symm
  obtain ⟨a,u,v,c,old,new,_,_⟩ := at_prefix p.eq same h closed
    ((span x).trans (span y).symm) []
  rw [List.append_nil] at old new
  exact retained_subset h fixed span (lost h sub old new)

end Virtual
end Orienteering.Growth.Completion
