import Orienteering.SeriesFieldPoly
import Orienteering.CutUniform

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

variable {g : Rat}

open Accuracy (Scaled stepSize extent times rounds)

variable {γ : Rat} {lo hi : List V} {J₀ : Instance V} {mask : V → Bool}


/-- The core uses its own, earlier multiplier grid. Only its upper end
has to cover the grid shared by the queries in the network. -/
theorem full_interval {coreTasks : List Job}
    (pc : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)
    (positive : 1 ≤ n) (budget : directCost I d₀ η limit α p₀ ≤ δ)
    (cover : Cover I A cfg t κ anchors d₀ η limit p₀ Z points (goalAt I b.a d₀ 0) δ)
    (common : ∀ x y, Z x → Z y → Cuts.Together I A t x y)
    (outside : ∀ g ∈ b.gaps, ∀ x y, Z x → Z y → ¬ Gap.usable g (x,y))
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (margin : Batch.Margin I d₀.groups walks anchors (2*cfg.g))
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (sub : es.Sublist (steps b.x b.y zs))
    (last : A b.y = true) (nn : 0 ≤ ρ) (close : Cuts.closeToEnds I p b.x b.y ρ)
    (here : job (Cuts.muted I p) A ∈ coreTasks) (cap : top limit js ≤ top limit coreTasks)
    (merged : Cuts.Covered I A t es) (protect : Cuts.Covered I A t H)
    (room : surcharge I.vertices.length cfg d₀ η t α κ
      (12*ρ + 4*t + Param.error I.vertices.length η) ≤ ε) :
    Cuts.Around I b.x b.y ρ zs H (Cuts.catalog (Cuts.muted I p) A coreTasks limit η m) ∨
      Interval I A b cfg l r η limit t κ α δ β ε m n p₀ js anchors points zs es d₀ L R walks Z := by
  rcases Cuts.uniform_split (limit := limit) pc.grid.fixed last nn close here pc.grid.mesh
    pc.grid.reach pc.pos sub merged protect with spl | uniform
  · exact .inl spl
  have bounds := local_gap pc.grid.here pc.grid.pair
  have area : Admissible b (sample I A l t) Z :=
    ⟨fun x y u v => (common x y u v).merged bounds.low pc.pos,outside⟩
  exact .inr ⟨pc,positive,budget,cover,area,marked,part,margin,incl,sub,
    fun rows lg => ⟨_,uniform l bounds.low
      (Rat.le_trans bounds.order (Rat.le_trans bounds.highBound cap)) rows lg,room⟩⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
