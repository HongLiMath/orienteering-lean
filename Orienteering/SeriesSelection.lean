import Orienteering.SeriesStages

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

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}


/- No monotonicity of ordinary rewards is needed. The choice of
a single interval for interpolation is made by DP.combine. -/
omit [DecidableEq V] in
theorem choose_stage (h : ∀ c ∈ cols, Coherent (grid js limit η m) (top limit js) ε c)
    (eq : total Column.target cols = quota) (nn : 0 ≤ ε) (room : total Column.base cols + ε ≤ res) :
    ∃ l r, Consecutive (grid js limit η m) l r ∧
      ∃ es, DP.Selection ((row cols ε l r).slots) es ∧ quota ≤ score es ∧ DP.cost es ≤ res := by
  obtain ⟨s,ss,tbl,initial,chain⟩ := stage_list h eq
  have prep : ∀ w ∈ s::ss, DP.Priced quota res w := by
    intro w m
    rw [← tbl] at m
    obtain ⟨⟨l,r⟩,mem,rfl⟩ := List.mem_map.mp m
    exact row_priced h (neighbor_pair.mp mem) nn eq room
  obtain ⟨v,hv,es,sel,k,p⟩ := DP.combine s ss initial chain prep
  rw [← tbl] at hv
  obtain ⟨⟨l,r⟩,mem,rfl⟩ := List.mem_map.mp hv
  exact ⟨l,r,neighbor_pair.mp mem,es,sel,k,p⟩

omit [DecidableEq V] in
theorem constant_column (a : DP.Arc V) (xs : List Rat) (endPrice ε : Rat)
    (pos : ∀ l r, Consecutive xs l r → 0 ≤ l) :
    Coherent xs endPrice ε ⟨a.credit,a.cost,[a],fun _ => a⟩ := by
  refine ⟨?_,Rat.le_refl⟩
  intro l r pair
  have := pos l r pair
  have le : a.cost ≤ a.cost + 4*l*(a.credit-a.credit) := by
    rw [show a.credit-a.credit = 0 by grind,Rat.mul_zero,Rat.add_zero]
    exact Rat.le_refl
  exact ⟨.head _,.head _,le,le,by grind,.stop _⟩

omit [DecidableEq V] in
theorem grid_price (js : List Job) (limit η : Rat) (m : Nat) :
    ∀ l r, Consecutive (grid js limit η m) l r → 0 ≤ l := by
  intro l r p
  exact (ordered_gap (top_nonnegative limit js) p).low

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
