import Orienteering.BinaryClockStep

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

variable {z : Clock V}

def replay (T : Tables V) (k w : Nat) (z : Clock V) : Nat → Eval (Clock V)
  | 0 => ⟨z,4⟩
  | n+1 =>
    let a := tick T k w z
    let r := replay T k w a.out n
    ⟨r.out,a.work+r.work+6⟩

def replayCost (k w n : Nat) := n*(tickCost k w+6)+4

theorem AtClock.replay_spec (a : AtClock I z c₀) (h : Data k T I B)
    (f : Track D b j w n I c₀.state) (tc : Dyad D b j c₀.time) :
    FitsClock I w (replay T k w z n).out (Param.replay I c₀ n) ∧
    (replay T k w z n).work ≤ replayCost k w n := by
  induction n generalizing j z c₀ with
  | zero =>
    exact ⟨⟨a,f.bound,f.clock_size (c₀:=c₀) tc⟩,by simp [replay,replayCost]⟩
  | succ n ih =>
    obtain ⟨v,c⟩ := a.tick_spec h f tc
    have t₀ : Bits.Reading D b j c₀ := ⟨f.fields,tc⟩
    obtain ⟨r,g⟩ := ih v (f.tick (c₀:=c₀)) (t₀.tick f.dist).time
    rw [replay,Param.replay_succ]
    refine ⟨r,?_⟩
    simp only [replayCost,Nat.succ_mul] at g ⊢
    omega

end Forest

end Orienteering.Binary
