import Orienteering.BinaryTrack

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


structure Period (V : Type) where
  before : Snapshot V
  move : Bid V

structure Journal (V : Type) where
  periods : List (Period V)
  last : Snapshot V

structure AtPeriod (I : Instance V) (w : Nat) (p : Period V) (q : Growth.Frame V) : Prop where
  state : View I p.before q.before
  size : Bound w q.before
  move : MatchesBid w p.move q.move

structure DescribesRun (I : Instance V) (w : Nat) (z : Journal V) (r : Growth.Record V) : Prop where
  periods : Paired (AtPeriod I w) z.periods r.periods
  last : View I z.last r.last
  size : Bound w r.last

theorem Maybe.empty {U W : Type} {P : U → W → Prop} {u : Option U} (a : Maybe P u Option.none) :
    u = Option.none := by cases a; rfl

theorem Maybe.value {U W : Type} {P : U → W → Prop} {u : Option U} {v : W}
    (a : Maybe P u (Option.some v)) : ∃ x, u = Option.some x ∧ P x v := by
  cases a with | some z => exact ⟨_,rfl,z⟩

def simulate (T : Tables V) (k w : Nat) (r : Snapshot V) : Nat → Eval (Journal V)
  | 0 => ⟨⟨[],r⟩,4⟩
  | n+1 =>
    let b := nextBid T k w r
    match b.out with
    | none => ⟨⟨[],r⟩,b.work+6⟩
    | some u =>
      let z := update T k w r u
      let s := simulate T k w z.out n
      ⟨⟨⟨r,u⟩::s.out.periods,s.out.last⟩,b.work+z.work+s.work+12⟩

def simulateCost (k w n : Nat) := n*(nextCost k w+updateCost k w+12)+4

theorem View.simulate_spec (a : View I r s) (h : Data k T I B) (f : Track D b j w n I s) :
    DescribesRun I w (simulate T k w r n).out (Growth.simulate I s n) ∧
    (simulate T k w r n).work ≤ simulateCost k w n := by
  induction n generalizing j r s with
  | zero => exact ⟨⟨.nil,a,f.bound⟩,by simp [simulate,simulateCost]⟩
  | succ n ih =>
    obtain ⟨z,u⟩ := a.next_spec h f.bound
    cases c : Growth.next I s with
    | none =>
      rw [c] at z
      simp only [simulate,Growth.simulate,c,z.empty]
      refine ⟨⟨.nil,a,f.bound⟩,?_⟩
      rw [simulateCost,Nat.succ_mul]
      omega
    | some o =>
      rw [c] at z
      obtain ⟨q,eq,d⟩ := z.value
      obtain ⟨ok,cost⟩ := a.update_spec h f.bound d (f.waiting c) (f.elapsed c)
      obtain ⟨v,e⟩ := ih ok (f.step c)
      have l : MatchesBid w q o := ⟨⟨d.amount.rep,f.waiting c⟩,d.event⟩
      simp only [simulate,Growth.simulate,c,eq]
      refine ⟨⟨.cons ⟨a,f.bound,l⟩ v.periods,v.last,v.size⟩,?_⟩
      rw [simulateCost,Nat.succ_mul]
      unfold simulateCost at e
      omega

end Forest

end Orienteering.Binary
