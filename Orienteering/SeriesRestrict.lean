import Orienteering.SeriesNoFlow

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


/-- Reuse the vertex type and the order of enumeration. Vertices
discarded from the local problem coincide with the first vertex and
have zero reward. The local growth routine admits zero distances. -/
def retract (x : V) (p : V → Bool) (v : V) := if p v then v else x

def focused (I : Instance V) (x : V) (p : V → Bool) : Instance V where
  vertices := I.vertices
  once := I.once
  complete := I.complete
  d v w := I.d (retract x p v) (retract x p w)
  diag _ := I.diag _
  symm _ _ := I.symm ..
  nonneg _ _ := I.nonneg ..
  triangle _ _ _ := I.triangle ..
  w v := if p v then I.w v else 0
  positive v := by split; exact I.positive _; exact Rat.le_refl

def back (x : V) (p : V → Bool) (v : V) := some (retract x p v)

omit [DecidableEq V] in
theorem retract_first (x : V) (p : V → Bool) : retract x p x = x := by simp [retract]

omit [DecidableEq V] in
theorem focused_ball (I : Instance V) (x : V) (p : V → Bool) (nn : 0 ≤ limit)
    (sub : ∀ v, p v → I.d x v ≤ limit) (u : V) :
    (focused I x p).d x u ≤ limit := by
  change I.d (retract x p x) (retract x p u) ≤ _
  rw [retract_first,retract]
  split
  · exact sub _ ‹_›
  rw [I.diag]
  exact nn

theorem focused_reward (I : Instance V) (x y : V) (o : List V)
    (all : ∀ v ∈ route x y o, p v = true) :
    reward (focused I x p) x y o = reward I x y o := by
  suffices ∀ vs, Orienteering.collect (focused I x p) (route x y o) vs =
      Orienteering.collect I (route x y o) vs from this I.vertices
  intro vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    by_cases m : v ∈ route x y o
    · rw [if_pos m,if_pos m]
      change (if p v then I.w v else 0) + _ = _
      rw [if_pos (all v m)]
    rw [if_neg m,if_neg m]

omit [DecidableEq V] in
theorem focused_length (I : Instance V) (x u y : V) (o : List V)
    (all : ∀ v ∈ route u y o, p v = true) :
    length (focused I x p) u y o = length I u y o := by
  induction o generalizing u with
  | nil =>
    change I.d (retract x p u) (retract x p y) = _
    simp only [length,retract,all _ (.head _),all y (.tail _ (.head _)),if_true]
  | cons v o ih =>
    have rest : ∀ w ∈ route v y o, p w = true := fun w m => all w (.tail _ m)
    rw [length,length,ih v rest]
    change I.d (retract x p u) (retract x p v) + _ = _
    simp only [retract,all _ (.head _),rest _ (.head _),if_true]

omit [DecidableEq V] in
theorem focused_pr (I : Instance V) (x : V) (p : V → Bool) (board : DP.Labels V)
    (new : ∀ v, p v → v ∉ board.past i₀ ∧ v ∈ board.past i₁) :
    Projection (focused I x p) I (back x p) board i₀ i₁ := by
  have keep (v : V) (h : 0 < (focused I x p).w v) : p v = true := by
    change 0 < (if p v then I.w v else 0) at h
    split at h
    · assumption
    exact False.elim (Rat.lt_irrefl h)
  constructor
  · intro u v w z l r
    rw [← Option.some.inj l,← Option.some.inj r]
    exact Rat.le_refl
  · intro v h
    have m := keep v h
    refine ⟨v,by simp [back,retract,m],?_,new v m⟩
    change (if p v then I.w v else 0) ≤ _
    rw [if_pos m]
    exact Rat.le_refl
  intro u v a b e
  simpa only [back,retract,keep u a,keep v b,if_true,Option.some.injEq] using e


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
