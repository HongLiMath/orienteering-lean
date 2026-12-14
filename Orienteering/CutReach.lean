import Orienteering.CutCluster
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}


theorem one_event (h : History I A lam fs s) (ok : next I s = some o)
    (b : Residual I Q μ (fs ++ [⟨s,o⟩])) :
    OneJoin Q μ (fs ++ [⟨s,o⟩]) s (step I s o) := by
  intro v w e
  obtain ⟨t,op⟩ := o
  cases op with
  | deactivate x => exact .inl e
  | join x y =>
    have adj := b.tight (h.event ok) (new_tight h ok)
    change ((s.advance I t).merge I x y).rep v = ((s.advance I t).merge I x y).rep w at e
    rcases (joined ..).mp e with eq | ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl eq
    · exact .inr ⟨x,y,l,r,adj⟩
    exact .inr ⟨y,x,l,r,by rw [b.symm,Rat.add_comm]; exact adj⟩

theorem contact (h : History I A lam fs s) (b : Residual I Q μ fs) :
    Contact Q μ fs s := by
  induction h with
  | beginRun =>
    refine ⟨fun _ _ => rfl,?_,?_⟩
    · intro v w _ e
      change v = w at e
      rw [e,b.diag]; exact Rat.le_refl
    intro v m
    obtain ⟨z,e,k⟩ := m
    change z = v at e
    subst z
    exact ⟨v,k,rfl,by rw [b.diag]; rw [Rat.zero_add]; exact Rat.le_refl⟩
  | @event fs s o h ok ih =>
    have nn := delay h.sound ok
    have prior := ih (b.past nn)
    exact (prior.wait h.sound nn).joined b (fun _ _ e => coarser I s o e) (one_event h ok b)

theorem contact_bound (h : History I A lam fs s) (b : Residual I Q μ fs)
    (m : reaches s Q x) :
    ∃ v, Q v ∧ s.rep x = s.rep v ∧ μ x v ≤ time fs := by
  obtain ⟨v,hv,e,le⟩ := (contact h b).near _ m
  refine ⟨v,hv,e,?_⟩
  have nn : 0 ≤ prices fs (spent Q x) := by
    clear m b le e
    induction h with
    | beginRun => exact Rat.le_refl
    | @event fs s o old ok ih =>
      rw [prices_next]
      have u := period_nn (g := spent Q x) s (delay old.sound ok)
        (by intro D; unfold spent atPoint; split <;> (try split) <;> grind)
      exact Rat.add_nonneg ih u
  grind

end

end Orienteering.Growth.Cuts
