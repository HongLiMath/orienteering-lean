import Orienteering.SeriesRedirect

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


/-- The same witnesses also work if further prescribed paths
are present. This is useful for concatenating windows. -/
def Rooted (I : Instance V) (A : V → Bool) (anchors : List V) (H : Pairs V) :=
  ∀ K : Pairs V, H ⊆ K → ∀ v, onPath H v →
    ∃ r ∈ anchors, A r ∧ (seed I K).name v = (seed I K).name r

theorem Rooted.anchored (a : Rooted I A anchors H) : Anchored I A H anchors :=
  a _ (fun _ m => m)

theorem Rooted.join (a : Rooted I A anchors H) (b : Rooted I A anchors H') :
    Rooted I A anchors (H ++ H') := by
  rintro K sub v ⟨e,m,w⟩
  rcases List.mem_append.mp m with m | m
  · exact a K (fun _ u => sub (List.mem_append.mpr (.inl u))) v ⟨e,m,w⟩
  exact b K (fun _ u => sub (List.mem_append.mpr (.inr u))) v ⟨e,m,w⟩

theorem Rooted.of_trail (I : Instance V) (p : A x) (m : x ∈ anchors) (d : Trail x y H) :
    Rooted I A anchors H :=
  fun _ sub _ yes => ⟨x,m,p,along I d (fun _ u => sub u) yes⟩

structure Trips (A : V → Bool) (anchors : List V) (z₀ : Zone V) (ts : List (Trip V)) : Prop where
  ok : ∀ u ∈ ts, A u.src ∧ A u.dst ∧ u.src ∈ anchors ∧ z₀.allowed u.src ∧
    z₀.allowed u.dst ∧ Trail u.src u.dst u.arcs ∧ z₀.Legal u.arcs

structure Kept (I : Instance V) (A : V → Bool) (anchors : List V) (z₀ : Zone V)
    (es : Pairs V) (α : Rat) (H : Pairs V) : Prop where
  net : ∀ v, total (divergence v) H = total (divergence v) es
  paths : Rooted I A anchors H
  legal : z₀.Legal H
  price : Reduced I es α H

theorem Kept.join (u : Kept I A anchors z₀ es D₀ H) (v : Kept I A anchors z₀ qs D₁ H')
    (le : D₀ + D₁ ≤ κ) : Kept I A anchors z₀ (es ++ qs) κ (H ++ H') := by
  refine ⟨?_,u.paths.join v.paths,?_,u.price.beside v.price le⟩
  · intro a
    rw [total_append,total_append,u.net,v.net]
  intro e m
  exact (List.mem_append.mp m).elim (u.legal e) (v.legal e)

theorem Leg.kept (d : Leg I z₀ κ x y es H) (s : Trail x y es) (p : A x) (m : x ∈ anchors) :
    Kept I A anchors z₀ es κ H :=
  ⟨fun a => (d.path.net a).trans (s.net a).symm,.of_trail I p m d.path,d.inside,d.part⟩

omit [DecidableEq V] in
theorem Trips.tail (a : Trips A anchors z₀ (e₀::ts)) : Trips A anchors z₀ ts :=
  ⟨fun _ m => a.ok _ (.tail _ m)⟩

theorem Trips.original (I : Instance V) (a : Trips A anchors z₀ ts) :
    Kept I A anchors z₀ (arcs ts) 0 (arcs ts) := by
  induction ts with
  | nil => exact ⟨fun _ => rfl,by intro _ _ _ m; simp [onPath,arcs] at m,
      by simp [Zone.Legal,arcs],.refl _ _ Rat.le_refl⟩
  | cons e ts ih =>
    obtain ⟨l,_,m,_,_,p,inside⟩ := a.ok e (.head _)
    have first := (Leg.original I p inside (show (0 : Rat) ≤ 0 from Rat.le_refl)).kept p l m
    exact first.join (ih a.tail) (by grind)


end Series

end Restricted

end Orienteering.Growth.Completion
