import Orienteering.SeriesQuota
import Orienteering.GroupBound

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


/-- Compared with the input edges, a path retains a subsequence
and adds a few edges paid at their full metric cost. -/
def Reduced (I : Instance V) (es : Pairs V) (D₀ : Rat) (H : Pairs V) :=
  ∃ ps ds : Pairs V, ps.Sublist es ∧ H.Perm (ps ++ ds) ∧ total (metric I) ds ≤ D₀

omit [DecidableEq V]

theorem Reduced.refl (I : Instance V) (es : Pairs V) (pos : 0 ≤ D₀) : Reduced I es D₀ es :=
  ⟨es,[],List.Sublist.refl _,by simp,pos⟩

theorem Reduced.beside (u : Reduced I es D₀ H) (v : Reduced I qs D₁ H')
    (le : D₀ + D₁ ≤ κ) : Reduced I (es ++ qs) κ (H ++ H') := by
  obtain ⟨p,r,a,b,c⟩ := u
  obtain ⟨q,s,d,e,f⟩ := v
  refine ⟨p ++ q,r ++ s,a.append d,(b.append e).trans ?_,?_⟩
  · simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := r) (l₂ := q)).append_right s).append_left p
  rw [total_append]
  grind

theorem Reduced.cons (e : V × V) (u : Reduced I es κ H) :
    Reduced I (e :: es) κ (e :: H) := by
  obtain ⟨p,r,a,b,c⟩ := u
  exact ⟨e::p,r,a.cons₂ e,b.cons e,c⟩

structure Leg (I : Instance V) (z₀ : Zone V) (κ : Rat) (x y : V) (es H : Pairs V) : Prop where
  path : Trail x y H
  inside : z₀.Legal H
  part : Reduced I es κ H

theorem Leg.original (I : Instance V) (d : Trail x y es) (inside : z₀.Legal es) (pos : 0 ≤ κ) :
    Leg I z₀ κ x y es es := ⟨d,inside,.refl I es pos⟩

theorem Leg.prepend (d : Leg I z₀ κ y z es H) (ok : z₀.inside (x,y)) :
    Leg I z₀ κ x z ((x,y)::es) ((x,y)::H) := by
  refine ⟨.cons d.path,?_,d.part.cons _⟩
  intro e m
  rcases List.mem_cons.mp m with rfl | m
  · exact ok
  exact d.inside _ m

structure Hub (I : Instance V) (z₀ : Zone V) (h : V) (κ : Rat) : Prop where
  allowed : z₀.allowed h
  diam : ∀ u v, z₀.allowed u → z₀.allowed v → 2*I.d u v ≤ κ

theorem Hub.nonneg (d : Hub I z₀ h κ) : 0 ≤ κ := by
  have := d.diam h h d.allowed d.allowed
  have := I.nonneg h h
  grind

theorem Hub.via (d : Hub I z₀ h κ) (es : Pairs V) (a : z₀.allowed x) (b : z₀.allowed y) :
    Leg I z₀ κ x y es [(x,h),(h,y)] := by
  constructor
  · exact .cons (.cons (.nil _))
  · intro e m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> simp [Zone.inside,d.allowed,a,b]
  refine ⟨[],_,List.nil_sublist _,List.Perm.refl _,?_⟩
  simp only [total,metric]
  have := d.diam x h a d.allowed
  have := d.diam h y d.allowed b
  grind


end Series

end Restricted

end Orienteering.Growth.Completion
