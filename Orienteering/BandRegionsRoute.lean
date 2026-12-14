import Orienteering.BandRegionsColumn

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
variable {areas : List (Region V)}

omit [DecidableEq V] in
theorem realize {col : Column V} (coh : Coherent (grid js limit η m) (top limit js) ε col)
    (nn : 0 ≤ ε) :
    ∃ e ∈ col.lines, col.target ≤ e.credit ∧ e.cost ≤ col.base + ε := by
  have h : ∀ z ∈ [col], Coherent (grid js limit η m) (top limit js) ε z := by
    simpa only [List.mem_singleton,forall_eq] using coh
  obtain ⟨l,r,_,es,sel,gain,cost⟩ := choose_stage h (quota := col.target)
    (by simp only [total,Rat.add_zero]) nn (res := col.base + ε) (by simp only [total,Rat.add_zero,Rat.le_refl])
  change DP.Selection [col.atPair l r] es at sel
  cases sel with
  | @cons s e ss es mem tail =>
    cases tail
    exact ⟨e,mem,by simpa [DP.score,total,Rat.add_zero] using gain,by simpa [DP.cost,total,Rat.add_zero] using cost⟩

def Meets (I : Instance V) (b : Plan V) (lines : List (DP.Arc V)) (zs : List V) (extra : Rat) :=
  ∃ e ∈ lines, ∃ w : List V, e.emit = b.x :: w ∧
    reward I b.x b.y zs ≤ e.credit ∧ e.credit ≤ reward I b.x b.y w ∧
    length I b.x b.y w ≤ 2*length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x) + extra

theorem route_bound (ok : ∀ l r, Consecutive (grid js limit η m) l r →
    Interval I A b cfg l r η limit t κ α δ β ε m n p₀ js anchors points zs es d₀ L R walks areas)
    (nn : 0 ≤ ε) :
    Meets I b (whole I A b cfg η limit m n p₀ js d₀) zs
      (regular I b cfg anchors points d₀ L R η limit t p₀ + ε) := by
  obtain ⟨_,coh⟩ := column ok
  obtain ⟨e,mem,gain,paid⟩ := realize coh nn
  change e ∈ whole I A b cfg η limit m n p₀ js d₀ at mem
  obtain ⟨w,eq⟩ := form_whole mem
  have emit : e.emit = b.x :: w := congrArg DP.Arc.emit eq
  have cost : e.cost = length I b.x b.y w + I.d b.a b.x - I.d b.a b.y :=
    congrArg DP.Arc.cost eq
  have safe := (whole_size ok).2 e mem
  rw [emit] at safe
  refine ⟨e,mem,w,emit,gain,safe,?_⟩
  change e.cost ≤ baseline I b zs + regular I b cfg anchors points d₀ L R η limit t p₀ + ε at paid
  unfold baseline at paid
  grind

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
