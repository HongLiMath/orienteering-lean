import Orienteering.BandRegionsCover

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

theorem demand_bound (fit : Fits I A anchors a d₀) :
    2*d₀.width I a + d₀.gain I ≤
      2*(total (metric I) (d₀.groups.flatMap Group.qs) + total (metric I) d₀.transitions) := by
  induction fit with
  | stop x off => simp only [Layout.width,Layout.gain,Layout.groups,Layout.transitions,
      List.flatMap_nil,total]; grind
  | gap eq _ ih => exact ih
  | win d _ ih =>
    obtain ⟨_,sz,spread⟩ := d.spread
    have long := Window.force_axis I d.lip d.req sz spread d.dev
    rw [total_append] at long
    rw [Layout.width,Layout.gain,Layout.groups,Layout.transitions,List.flatMap_append,
      total_append,total_append]
    grind

theorem peak_goal (fit : Fits I A anchors a d₀) :
    goalAt I a d₀ 0 ≤ total (metric I) (d₀.groups.flatMap Group.qs) := by
  have h := demand_bound fit
  have nn := total_nonneg d₀.transitions (f := metric I) (fun e _ => I.nonneg _ _)
  have half : d₀.gain I/2*2 = d₀.gain I := Rat.div_mul_cancel (by decide)
  unfold goalAt movement
  grind

theorem funded (fit : Fits I A anchors a d₀) (ap : 0 ≤ α)
    (direct : total (metric I) (d₀.groups.flatMap Group.qs) + 4*α ≤ (B:Rat)*g)
    (cheap : total (metric I) d₀.transitions ≤ α)
    (precise : precision I d₀.groups η limit p₀ ≤ 2*α) :
    Carve.Funded I d₀ η limit α (goalAt I a d₀ 0) g B p₀ := by
  have h := peak_goal fit
  constructor
  · grind
  · rw [directCost]; grind
  · rw [directCost]; grind

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
