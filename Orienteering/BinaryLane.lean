import Orienteering.BinaryFromOffers

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}


structure Offers (V : Type) where
  ports : List (Port V)
  fixed : List (Proposal V)
  rows : List (Proposal V)

def offersFor (I : Instance V) (s t : V) (d : Draft V) : Offers V :=
  ⟨d.extraPorts,d.extraWalks,emitted (d.makeBook I s t)⟩

def laneOffers (σ : Calibration.Choice) (I : Instance V)
    (s t : V) (pos : 0 < R) (j : Mode) :=
  offersFor (subdivide I (stepsize σ)) (.inl s) (.inl t) (Calibration.draft σ I s t j pos)

def laneNet (σ : Calibration.Choice) (N k : Nat) (T : Tables V)
    (J : Tables (Node V (stepsize σ))) (s t : V) (p : Fraction)
    (o : Offers (Node V (stepsize σ))) :=
  let l := stepsize σ
  let A := orderSub l N
  let b := subWidth l N k
  let d := config σ
  fromOffers T J k b k (widthSub l N) (innerCap d A) (stateBound d A)
    (arcCap d A) (traceCap d A) s t o.ports o.fixed o.rows p

def laneNetCost (σ : Calibration.Choice) (N k : Nat) :=
  let l := stepsize σ
  let A := orderSub l N
  let b := subWidth l N k
  let d := config σ
  fromOffersCost N A k b k (widthSub l N) (innerCap d A)
    (stateBound d A) (arcCap d A) (traceCap d A)

theorem Data.lane_net {J : Tables (Node V (stepsize σ))}
    (a : Data k T I B) (h : Data (subWidth (stepsize σ) I.vertices.length k)
      J (subdivide I (stepsize σ)) 0) (s t : V) (pos : 0 < R) (j : Mode) (v : Holds k p R) :
    let z := laneNet σ I.vertices.length k T J s t p (laneOffers σ I s t pos j)
    NetworkCopy (emitBits I.vertices.length k (laneSize σ I.vertices.length)) z.out
      (Calibration.lane σ I s t pos j) ∧
    z.work ≤ laneNetCost σ I.vertices.length k := by
  let l := stepsize σ
  let A := subdivide I l
  let N := I.vertices.length
  let d := Calibration.draft σ I s t j pos
  have u := inner_size (config σ) A (.inl s) (.inl t) (σ.mesh R)
    (radiusOf R j) (Calibration.valid σ j pos).nn
  have f := inner_card (config σ) A (.inl s) (.inl t) (σ.mesh R)
    (radiusOf R j) (Calibration.valid σ j pos).nn
  have e : A.vertices.length = orderSub l N := all_length ..
  rw [e] at u f
  have co := a.from_offers (d := d) (s := s) (t := t) h u f (widthSub l N) v
    (extra := emitted (RouteTable.tab I s t d)) rfl
  obtain ⟨r,w⟩ := co
  have le : (subdivide I (stepsize σ)).vertices.length = orderSub l N := e
  rw [le] at w
  simp only [Calibration.lane,steps_eq]
  exact ⟨r,w⟩

end Orienteering.Binary
