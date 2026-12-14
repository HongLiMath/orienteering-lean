import Orienteering.SeriesSpokes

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


def connect (h : V) (ts ps₀ : List (Trip V)) : Moves V :=
  convert h ts ++ (spokes h ts,spokes h ps₀) :: convert h ps₀

omit [DecidableEq V] in
theorem connect_size (h : V) (ts ps₀ : List (Trip V)) :
    (connect h ts ps₀).length =
      (arcs ts).length + ts.length + (arcs ps₀).length + ps₀.length + 1 := by
  simp only [connect,List.length_append,List.length_cons,convert_size]
  omega

/-- During the conversion we can always charge a subsequence of
one of the two solutions. The balance is the original one. -/
structure Between (I : Instance V) (A : V → Bool) (anchors : List V) (z₀ : Zone V)
    (qs : Pairs V) (ts ps₀ : List (Trip V)) (α : Rat) (H : Pairs V) : Prop where
  net : ∀ v, total (divergence v) H = total (divergence v) qs
  paths : Rooted I A anchors H
  legal : z₀.Legal H
  price : Reduced I (arcs ts) α H ∨ Reduced I (arcs ps₀) α H

theorem Kept.left (u : Kept I A anchors z₀ (arcs ts) ((ts.length : Rat)*κ) H)
    (p : Paired qs ts) (ps₀ : List (Trip V)) :
    Between I A anchors z₀ qs ts ps₀ ((qs.length : Rat)*κ) H := by
  have size : ts.length = qs.length := by simpa using congrArg List.length p.froms
  rw [← size]
  exact ⟨fun v => (u.net v).trans (p.net v),u.paths,u.legal,.inl u.price⟩

theorem Kept.right (u : Kept I A anchors z₀ (arcs ps₀) ((ps₀.length : Rat)*κ) H)
    (p : Paired qs ps₀) (ts : List (Trip V)) :
    Between I A anchors z₀ qs ts ps₀ ((qs.length : Rat)*κ) H := by
  have size : ps₀.length = qs.length := by simpa using congrArg List.length p.froms
  rw [← size]
  exact ⟨fun v => (u.net v).trans (p.net v),u.paths,u.legal,.inr u.price⟩

theorem connect_spec (hub : Hub I z₀ h κ) (fixed : A a)
    (d : Trips A anchors z₀ ts) (p : Paired qs ts)
    (f : Trips A anchors z₀ ps₀) (q : Paired qs ps₀) :
    Through (Both I A κ (Between I A anchors z₀ qs ts ps₀ ((qs.length : Rat)*κ)))
      (connect h ts ps₀) (arcs ts) (arcs ps₀) := by
  unfold connect
  apply Through.append (H' := spokes h ts)
  · exact (convert_spec d hub).rev.map id (fun _ _ m u =>
      ⟨m,u.1,u.2.1.left p _,u.2.2.left p _⟩)
  have a₁ := (d.spokes hub).left p ps₀
  have a₂ := (f.spokes hub).right q ts
  exact .trans (.step (.head _) ⟨.same I fixed hub.nonneg (common h p q),a₁,a₂⟩)
    ((convert_spec f hub).map id (fun _ _ m u =>
      ⟨.tail _ m,u.1,u.2.1.right q _,u.2.2.right q _⟩))


end Series

end Restricted

end Orienteering.Growth.Completion
