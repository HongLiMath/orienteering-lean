import Orienteering.SeriesFollow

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
theorem Supply.between (afford : ∀ H, P H → Affordable I A fs anchors δ H)
    (p : Through (Both I A κ P) ms H H') (lo : τ ≤ saving I fs anchors H)
    (hi : τ ≤ saving I fs anchors H') :
    Through (Both I A κ (Extended I A anchors Z fs (τ-κ-κ) P)) (augment rings ms) H H' := by
  simpa only [select,if_pos lo,if_pos hi] using stock.follow hist afford p

theorem Extra.parity (z : Extra I A anchors Z K) (x : V) : Euler.Parity x x K := by
  intro v
  exact ⟨0,.zero,by rw [z.net]; unfold divergence; grind⟩

theorem append_pattern {p : V → Rat} (d : Gap.Pattern p x y gs₀ H W) (u : Euler.Parity y y K) :
    Gap.Pattern p x y gs₀ (H ++ K) W := by
  induction d with
  | nil x =>
    have a := Gap.Pattern.window (p := p) u (.nil x)
    simpa only [List.append_nil,List.nil_append,show p x - p x = 0 by grind,Rat.add_zero] using a
  | gap g _ ih => exact .gap g (ih u)
  | window m _ ih =>
    rw [List.append_assoc]
    exact .window m (ih u)

def Admissible (b : Plan V) (q : State V) (Z : Region V) :=
  (∀ x y, Z x → Z y → q.rep x = q.rep y) ∧
  ∀ g ∈ b.gaps, ∀ x y, Z x → Z y → ¬ Gap.usable g (x,y)

theorem Extra.ready (z : Extra I A anchors Z K) (area : Admissible b q Z)
    (d : Ready I A b q anchors β W L R H) :
    Ready I A b q anchors β W L R (H ++ K) := by
  have path : Anchored I A (H ++ K) anchors := by
    have hh : Rooted I A anchors H := by
      intro Y sub v mv
      obtain ⟨a,m,f,e⟩ := d.paths v mv
      have co : Coarser (seed I H) (seed I Y) := by
        have a : Same (seed I (H ++ Y)) (seed I Y) := by
          apply same_of_cover
          · intro e m
            exact Virtual.covers I ((List.mem_append.mp m).elim (fun k => sub k) id)
          intro e m
          exact Virtual.covers I (List.mem_append.mpr (.inr m))
        intro x y same
        apply a.1
        rw [seed,Wood.scan_append]
        exact Wood.scan_unites I Y same
      exact ⟨_,m,f,co e⟩
    exact (hh.join z.paths).anchored
  obtain ⟨f,U,F₁,F₂,layout,geo,le⟩ := d.suit.witness
  refine ⟨?_,path,d.suit.fixed,d.suit.pins,d.suit.expand,
    f,U,F₁,F₂,append_pattern layout (z.parity _),?_,le⟩
  · intro e m
    rcases List.mem_append.mp m with u | u
    · exact d.merged e u
    exact area.1 _ _ (z.inside e u).1 (z.inside e u).2
  intro ds sub
  have g := geo ds sub
  refine ⟨g.pos,g.lip,g.order,g.low,g.high,?_,g.between⟩
  intro j mj e me
  rcases List.mem_append.mp me with u | u
  · exact g.outside j mj e u
  exact area.2 j mj _ _ (z.inside e u).1 (z.inside e u).2


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
