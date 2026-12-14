import Orienteering.CutContact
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


theorem Contact.wait (ct : Contact Q μ fs s) (a : Sound I A s) (nn : 0 ≤ o.1) :
    Contact Q μ (fs ++ [⟨s,o⟩]) s := by
  refine ⟨?_,ct.flat,?_⟩
  · intro v f
    rw [prices_next,ct.zero v f,frozen s _ f,Rat.zero_add]
  intro v m
  obtain ⟨u,inQ,e,h⟩ := ct.near v m
  refine ⟨u,inQ,e,?_⟩
  rw [prices_next,time_next]
  have := spend_le a nn Q v
  grind

def OneJoin (Q : Region V) (μ : V → V → Rat) (fs : List (Frame V)) (s q : State V) :=
  ∀ v w, q.rep v = q.rep w → s.rep v = s.rep w ∨
    ∃ x y, s.rep v = s.rep x ∧ s.rep w = s.rep y ∧
      μ x y ≤ prices fs (spent Q x) + prices fs (spent Q y)

theorem Contact.joined (ct : Contact Q μ fs s) (b : Residual I Q μ fs)
    (coarse : ∀ ⦃v w⦄, s.rep v = s.rep w → q.rep v = q.rep w)
    (via : OneJoin Q μ fs s q) : Contact Q μ fs q := by
  have prev (v) (no : ¬reaches q Q v) : ¬reaches s Q v := by
    rintro ⟨z,e,m⟩
    exact no ⟨z,coarse e,m⟩
  refine ⟨fun v f => ct.zero v (prev v f),?_,?_⟩
  · intro v w no e
    have a := prev v no
    rcases via v w e with eq | ⟨x,y,l,r,h⟩
    · exact ct.flat v w a eq
    have c := prev w (fun m => no ((reaches_eq e).mpr m))
    rw [ct.zero x (mt (reaches_eq l).mpr a),ct.zero y (mt (reaches_eq r).mpr c)] at h
    have := ct.flat v x a l
    have t := ct.flat w y c r
    rw [b.symm] at t
    have := b.triangle v x w
    have := b.triangle x y w
    grind
  intro v m
  by_cases early : reaches s Q v
  · obtain ⟨w,hit,eq,h⟩ := ct.near v early
    exact ⟨w,hit,coarse eq,h⟩
  obtain ⟨z,e,f⟩ := m
  change q.rep z = q.rep v at e
  rcases via v z e.symm with eq | ⟨x,y,l,r,h⟩
  · exact False.elim (early ⟨z,eq.symm,f⟩)
  obtain ⟨w,m,eq,old⟩ := ct.near y ⟨z,r,f⟩
  refine ⟨w,m,e.symm.trans (coarse (r.trans eq)),?_⟩
  rw [ct.zero v early]
  rw [ct.zero x (mt (reaches_eq l).mpr early)] at h
  have := ct.flat v x early l
  have := b.triangle v x w
  have := b.triangle x y w
  grind

end

end Orienteering.Growth.Cuts
