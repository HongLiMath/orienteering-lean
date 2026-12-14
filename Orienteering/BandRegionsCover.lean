import Orienteering.BandRegionsSamples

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

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

namespace Regions
variable {g : Rat} {B K : Nat} {j : Group V}

def pad (a : V) (d : Layout V) (Z : List V) (count : Nat) : List V :=
  Z ++ List.replicate (d.groups.length+1+count+2) a

omit [DecidableEq V] in
theorem square (a b c : Nat) :
    a*a + 2*(b*c + 1) ≤ (a+(b+c+2))*(a+(b+c+2)) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm c b]
  omega

omit [DecidableEq V] in
theorem pad_bound (a : V) (d : Layout V) (I : Instance V) (Z : List V) (cfg : Scheme V)
    (W : Rat) :
    Z.length*Z.length + 2*((areas I d W).length*cfg.large + 1) ≤
      cutoff cfg (pad a d Z cfg.large) := by
  simp only [areas,cutoff,pad,List.length_cons,List.length_map,List.length_append,List.length_replicate]
  exact Nat.le_trans (square _ _ _) (Nat.le_add_right _ _)

theorem cover (s : Samples I A d₀ t rad (rad+t+κ) anchors)
    (gp : 0 < g) (nn : 0 ≤ t) (rp : 0 ≤ rad) (ratio : κ = (K:Rat)*g)
    (edge : 2*g+4*t+2*(rad+t)+4*(rad+t) ≤ κ)
    (earn : g ≤ 2*g-2*(rad+t)-4*(rad+t))
    (fund : Carve.Funded I d₀ η limit α ceiling g B p₀) (a : V) :
    let cfg := Carve.stock g (base d₀) B K
    Cover I A cfg t κ anchors d₀ η limit p₀ (areas I d₀ (rad+t+κ))
      (pad a d₀ anchors cfg.large) ceiling ((Carve.cash B K:Rat)*g) := by
  dsimp only
  refine ⟨gp,Nat.mul_le_mul_left 4 (Nat.le_add_right _ _),⟨_,.head _⟩,
    ⟨rad+t,rad+t,anchors,pad_bound ..,?_,near I d₀ (rad+t) κ,edge,?_,?_⟩,?_⟩
  · exact s.sites (g := g) (by grind) (by grind)
  · exact Carve.stock_share earn fund.ask fund.base
  · exact Carve.stock_share earn (Rat.le_trans fund.ask (Carve.cash_le gp B K)) Rat.le_refl
  rw [← Carve.cash_enough,ratio]
  have := fund.base
  simp only [Carve.stock]
  grind

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
