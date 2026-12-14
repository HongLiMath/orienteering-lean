import Orienteering.BinaryAdmitOffer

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

variable {xs ys : List V} {o : Proposal V} {L : DP.Labels V}
    {j₀ : Nat} {offs : List (Proposal V)}

variable {X : Type} {F : X → Eval Bool} {G : X → Bool} {us : List X}


def offer (T : Tables V) (k w n : Nat) (s : V) (L : DP.Labels V) (o : Proposal V) :=
  let x := L.vertex o.src
  let z := L.vertex o.dst
  let read := 64*(n+1)
  match o.action with
  | .link =>
    let d := step T k w s x z
    (⟨Label.mk o.src o.dst [x] zero d.out,d.work+read+12⟩ : Eval _)
  | .walk y vs =>
    let path := route x y vs
    let u := newCredit T k (L.past o.src) (L.past o.dst) path
    let d := fee T k w s x y z vs
    ⟨Label.mk o.src o.dst path u.out d.out,
      u.work+d.work+read+8*(vs.length+2)+12⟩

def offerCost (k w n m : Nat) :=
  stepCost k w + (newCost k (m+2) + feeCost k w m) + 64*(n+1) + 8*(m+2) + 12

theorem Data.offer_correct (h : Data k T I B) (s : V) (L : DP.Labels V) (n : Nat)
    (l : Growth.Completion.Payload.volume o ≤ m) (b : walkWidth k m ≤ w) :
    Labelled (emitBits I.vertices.length k m) (offer T k w n s L o).out (emitAt I s L o) := by
  have r : radiusBits k ≤ walkWidth k m := by unfold walkWidth; omega
  obtain ⟨i,j,g⟩ := o
  cases g with
  | link =>
    have d := h.step_holds (Nat.le_trans r b) s (L.vertex i) (L.vertex j)
    simp only [offer,emitAt]
    exact ⟨rfl,rfl,rfl,Holds.zero _,d.mono (Nat.le_trans r (Nat.le_add_left ..))⟩
  | walk y vs =>
    change vs.length ≤ m at l
    have d := h.fee_holds s (L.vertex i) y (L.vertex j) (xs := vs) l b
    have c := h.new_holds L i j (route (L.vertex i) y vs)
    simp only [offer,emitAt]
    exact ⟨rfl,rfl,rfl,c.mono (Nat.le_add_right ..),d.mono (Nat.le_add_left ..)⟩

theorem Data.offer_work (h : Data k T I B) (s : V) (w n : Nat)
    (f : ∀ i, (L.past i).length ≤ k) (l : Growth.Completion.Payload.volume o ≤ m) :
    (offer T k w n s L o).work ≤ offerCost k w n m := by
  obtain ⟨i,j,g⟩ := o
  cases g with
  | link =>
    have u := h.step_work w s (L.vertex i) (L.vertex j)
    simp only [offer,offerCost]
    omega
  | walk y vs =>
    change vs.length ≤ m at l
    have a : (route (L.vertex i) y vs).length ≤ m+2 := by
      simp only [route,List.length_append,List.length_cons,List.length_nil]; omega
    have q := h.new_work (f i) (f j) a
    have r := h.fee_work s (L.vertex i) y (L.vertex j) w l
    have u := Nat.le_trans (Nat.add_le_add q r) (Nat.le_add_left _ (stepCost k w))
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right u _)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right l 2))) 12

end Orienteering.Binary
