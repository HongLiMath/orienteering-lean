import Orienteering.BinaryForestPoly

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}

open Growth.Param (Cursor Term)
variable {c₀ : Cursor V}


structure Clock (V : Type) where
  state : Snapshot V
  time : Fraction

structure AtClock (I : Instance V) (z : Clock V) (c : Cursor V) : Prop where
  state : View I z.state c.state
  time : Represents z.time c.time

structure FitsClock (I : Instance V) (w : Nat) (z : Clock V) (c : Cursor V) : Prop
    extends AtClock I z c where
  bound : Bound w c.state
  clock : Size w c.time

variable {z : Clock V}

omit [DecidableEq V] in
theorem Track.idle (h : Track D b j w (n+1) I s) : Track D b (j+5) w n I s := by
  have u := h.room
  have e := h.live
  exact ⟨h.pos,h.den,h.dist,h.fields.mono (by omega),by omega,h.roots,by omega⟩

theorem Track.tick (h : Track D b j w (n+1) I c₀.state) :
    Track D b (j+5) w n I (Param.tick I c₀).state := by
  unfold Param.tick
  split
  · exact h.idle
  next v e =>
    split
    · exact h.step e
    · exact h.idle

omit [DecidableEq V] in
theorem Track.clock_size (h : Track D b j w n I c₀.state) (t : Dyad D b j c₀.time) :
    Size w c₀.time :=
  (t.size h.pos h.den).mono (by have := h.room; omega)

def tick (T : Tables V) (k w : Nat) (z : Clock V) :=
  let a := nextBid T k w z.state
  match a.out with
  | none => (⟨z,a.work+4⟩ : Eval _)
  | some b =>
    let t := atMost (w+1) b.1 z.time
    if t.out then
      let u := update T k w z.state b
      let l := rsub (w+1) z.time b.1
      ⟨⟨u.out,l.out⟩,a.work+t.work+u.work+l.work+12⟩
    else ⟨z,a.work+t.work+6⟩

def tickCost (k w : Nat) :=
  nextCost k w+(lessCost (w+1)+2)+updateCost k w+(addCost (w+1)+2)+12

end Forest

end Orienteering.Binary
