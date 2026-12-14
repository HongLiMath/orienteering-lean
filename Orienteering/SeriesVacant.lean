import Orienteering.SeriesBare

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

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}

variable {book : Book V} {b₀ : V} {save save' ref' fee' quota' : Rat} {o : List V}

open Strip (starts ends along_join)

variable {loS hiS : Strip.State V} {ports : List (Port V)} {extras : List (Proposal V)} {queries : List (Query V)}

variable {args : Draft V}


theorem plain_cost (I : Instance V) (x y : V) (η limit : Rat) (p₀ : Nat) :
    directCost I (plainLayout x y) η limit 0 p₀ = precision I [] η limit p₀ := by
  simp only [directCost,plainLayout,Layout.groups,Layout.transitions,List.flatMap_nil,total,
    Rat.zero_add,Rat.add_zero]

theorem plain_goal (I : Instance V) (x y : V) :
    goalAt I x (plainLayout x y) 0 = 0 := by
  simp only [goalAt,movement,plainLayout,Layout.width,Layout.gain,Layout.transitions,total,Rat.mul_zero]
  rw [Rat.div_def,Rat.zero_mul]; grind

theorem plain_cover (gp : 0 < τ) (small : precision I [] η limit p₀ ≤ τ) :
    Cover I A (bareScheme τ) 0 (2*τ) [] (plainLayout x y) η limit p₀
      (fun _ => False) [] (goalAt I x (plainLayout x y) 0) (3*τ) := by
  refine ⟨gp,by exact (show 1 ≤ 4 by decide),⟨0,0,?_,?_,?_,?_,?_⟩,?_⟩
  · constructor <;> simp [bareScheme]
  · simp [Neighborhood,bareScheme]
  · simp only [bareScheme]; grind
  · rw [plain_goal,plain_cost]
    change 2*0 + 2*precision I [] η limit p₀ ≤ ((1:Nat) : Rat)*(2*τ - 2*0 - 4*0)
    rw [show ((1:Nat):Rat) = 1 by decide]; grind
  · rw [plain_goal]
    change 2*0 + 2*(3*τ) ≤ ((4:Nat) : Rat)*(2*τ - 2*0 - 4*0)
    rw [show ((4:Nat):Rat) = 4 by decide]; grind
  rw [plain_cost]
  simp only [bareScheme,show ((1:Nat):Rat) = 1 by decide]
  grind

theorem plain_interval (grid : Mix.Grid I A x l r η limit m js) (last : A y = true)
    (gp : 0 < τ) (pp : 0 < p₀) (small : precision I [] η limit p₀ ≤ τ)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (ctrl : ∀ rows, Ledger I A l (run I A l).periods (run I A l).last rows →
      ∃ bound, Prune.Path.Control I.d (I.vertices.flatMap rows) x y zs [] bound ∧
        surcharge I.vertices.length (bareScheme τ) (plainLayout x y) η 0 0 (2*τ) bound ≤ ε) :
    Interval I A (plainPlan x y) (bareScheme τ) l r η limit 0 (2*τ) 0 (3*τ) 0 ε m 1 p₀ js
      [] [] zs [] (plainLayout x y) zeroSide zeroSide (fun _ => []) (fun _ => False) := by
  refine ⟨plain_data grid last gp pp,by decide,?_,plain_cover gp small,?_,?_,?_,?_,incl,
    List.nil_sublist _,ctrl⟩
  · rw [plain_cost]; grind
  · simp [Admissible]
  · simp [Reserve.Marked,plainLayout,Layout.groups]
  · intro _ _ _
    exact Rat.le_refl
  constructor <;> simp [plainLayout,Layout.groups]


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
