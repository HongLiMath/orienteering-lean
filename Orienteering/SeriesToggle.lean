import Orienteering.SeriesSelect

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

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable (hist : History I A lam fs s) (stock : Supply I A fs anchors Z a κ τ δ rings)


include hist stock in
theorem Supply.toggle (m : P H) (lo : τ-κ ≤ saving I fs anchors H)
    (hi : τ-κ ≤ saving I fs anchors (H ++ arcs rings)) :
    Through (Both I A κ (Extended I A anchors Z fs (τ-κ-κ) P))
      (build H rings) H (H ++ arcs rings) := by
  have ok := build_spec hist stock.nn stock.fixed stock.loops lo hi
  exact ok.map id (fun _ _ m' p => ⟨m',p.1,⟨_,m,p.2.1⟩,⟨_,m,p.2.2⟩⟩)

include hist stock in
theorem Supply.off (m : P H) (d : Affordable I A fs anchors δ H)
    (enough : τ-κ ≤ saving I fs anchors H) :
    Through (Both I A κ (Extended I A anchors Z fs (τ-κ-κ) P))
      (build H rings) H (select I fs anchors τ rings H) := by
  have le := stock.bound hist d
  unfold select at le ⊢
  split
  · exact .stay _
  next bad =>
    rw [if_neg bad] at le
    have := stock.nn
    exact stock.toggle hist m enough (by grind)

include hist stock in
theorem Supply.on (m : P H) (enough : τ-κ ≤ saving I fs anchors (H ++ arcs rings)) :
    Through (Both I A κ (Extended I A anchors Z fs (τ-κ-κ) P))
      (build H rings) (H ++ arcs rings) (select I fs anchors τ rings H) := by
  unfold select
  split
  · next yes =>
    have := stock.nn
    exact (stock.toggle hist m (by grind) enough).rev
  exact .stay _

/-- Offer the original insertion, the same insertion in the
presence of the loops, and all loop changes at the second state. -/
def handoff (rings : List (Trip V)) (H H' : Pairs V) : Moves V :=
  (H,H') :: (H ++ arcs rings,H' ++ arcs rings) :: build H' rings

include hist stock in
theorem Supply.one (afford : ∀ H, P H → Affordable I A fs anchors δ H)
    (p : Both I A κ P H H') :
    Through (Both I A κ (Extended I A anchors Z fs (τ-κ-κ) P))
      (handoff rings H H') (select I fs anchors τ rings H) (select I fs anchors τ rings H') := by
  have l := afford _ p.2.1
  have r := afford _ p.2.2
  have nn := stock.nn
  have add : build H' rings ⊆ handoff rings H H' := fun _ m => .tail _ (.tail _ m)
  by_cases high : τ ≤ saving I fs anchors H
  · rw [select,if_pos high]
    have rise := push hist l.1 p.1
    have next : τ-κ ≤ saving I fs anchors H' := by grind
    exact .trans (.step (.head _)
      ⟨p.1,base_ok p.2.1 (by grind) A Z,base_ok p.2.2 (by grind) A Z⟩)
      ((stock.off hist p.2.2 r next).mono add)
  have boosted := stock.bound hist l
  rw [select,if_neg high] at boosted ⊢
  have edit := p.1.right (arcs rings)
  have rise := push hist (l.1.join (complete stock.loops).paths) edit
  have next : τ-κ ≤ saving I fs anchors (H' ++ arcs rings) := by grind
  exact .trans (.step (.tail _ (.head _)) ⟨edit,
    full_ok p.2.1 (by grind) stock.loops,full_ok p.2.2 (by grind) stock.loops⟩)
    ((stock.on hist p.2.2 next).mono add)


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
