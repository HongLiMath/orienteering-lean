import Orienteering.SeriesField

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


theorem muted_reward (I : Instance V) (x y : V) (o : List V)
    (all : ∀ v ∈ route x y o, mask v = true) :
    reward (Cuts.muted I mask) x y o = reward I x y o := by
  suffices ∀ vs, Orienteering.collect (Cuts.muted I mask) (route x y o) vs =
      Orienteering.collect I (route x y o) vs from this I.vertices
  intro vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    by_cases m : v ∈ route x y o
    · rw [if_pos m,if_pos m]
      change (if mask v then I.w v else 0) + _ = _
      rw [if_pos (all v m)]
    rw [if_neg m,if_neg m]

omit [DecidableEq V] in
theorem muted_length (I : Instance V) (x y : V) (o : List V) (mask : V → Bool) :
    length (Cuts.muted I mask) x y o = length I x y o := by
  induction o generalizing x with
  | nil => rfl
  | cons v o ih => rw [length,length,ih v]; rfl

omit [DecidableEq V] in
theorem muted_pr (I : Instance V) (x : V) (p mask : V → Bool) (board : DP.Labels V)
    (new : ∀ v, mask v → v ∉ board.past i₀ ∧ v ∈ board.past i₁) :
    Projection (Cuts.muted (focused I x p) mask) I (back x p) board i₀ i₁ := by
  have keep (v : V) (h : 0 < (Cuts.muted (focused I x p) mask).w v) :
      mask v = true ∧ p v = true := by
    change 0 < (if mask v then (if p v then I.w v else 0) else 0) at h
    split at h
    · split at h
      · exact ⟨by assumption,by assumption⟩
      exact False.elim (Rat.lt_irrefl h)
    exact False.elim (Rat.lt_irrefl h)
  constructor
  · intro u v w z l r
    rw [← Option.some.inj l,← Option.some.inj r]
    exact Rat.le_refl
  · intro v h
    obtain ⟨e,m⟩ := keep v h
    refine ⟨v,by simp [back,retract,m],?_,new v e⟩
    change (if mask v then (if p v then I.w v else 0) else 0) ≤ _
    rw [if_pos e,if_pos m]
    exact Rat.le_refl
  intro u v a b e
  simpa only [back,retract,(keep u a).2,(keep v b).2,if_true,Option.some.injEq] using e

theorem field_located (I : Instance V) (x y a b : V) (ports : List (Port V))
    (left : (labels I a b ports).vertex i₀ = x)
    (last : I.d x y ≤ limit)
    (new : ∀ v, Cuts.available I a x y γ lo hi v →
        v ∉ (labels I a b ports).past i₀ ∧ v ∈ (labels I a b ports).past i₁)
    (size : i₁ ≤ ports.length+1)
    (sub : (labels I a b ports).past i₀ ⊆ (labels I a b ports).past i₁) :
    Located (field I a x y γ limit lo hi) (plainPlan x y) I a b y
      (back x (ball I x limit)) ports i₀ i₁ := by
  refine ⟨muted_pr I x _ _ _ new,?_,?_,size,sub⟩
  · simp only [plainPlan,back,retract_first,left]
  simp [plainPlan,back,retract,ball,last]


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
