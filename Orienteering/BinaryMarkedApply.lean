import Orienteering.BinaryMarkedFour

namespace Orienteering.Binary

namespace Marked
open Bits Growth Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Growth.Completion.Virtual
open Growth.Meter (Result)
open Evaluation (charged joinRows)
open Mixing (Sim PairReady)
open Flow (Charge)
open Forest (Journal)

variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {u v orig : V} {left right : List (Charge V)} {f f' : Landmark.Proposal V}
    {d : Landmarks.Task V} {plan : Completion.Plan V} {cfg : Landmarks.Config}
    {g : Landmarks.Guess V} {π : Fraction × Fraction} {θ : Rat × Rat}
    {α β : Journal V} {r s : Growth.Record V}

def applyPair (T : Tables V) (k c l h n j m : Nat) (ok : ∃ I B, Data k T I B)
    (plan : Completion.Plan V) (α β : Journal V) (p a q : Fraction)
    (xs ys : List (Landmark.Proposal V)) :=
  let x := Mixing.readJournal c α
  let y := Mixing.readJournal c β
  let u := Flow.increments T k c α.periods
  let v := Flow.increments T k c β.periods
  let z := four T k c l h n j m k (Mixing.instanceOf T k ok) plan α β x.out y.out
    u.out v.out p a q xs ys
  (⟨z.out,x.work+y.work+u.work+v.work+Mixing.overhead k c j*z.work+16⟩ : Eval _)

def applyCost (k c l h n j m : Nat) :=
  let r := Mixing.journalCost c n
  let t := Flow.incrementsCost k c
  r+r+t+t+Mixing.overhead k c j*((factor k c l h n j m k+1)*n)+16

theorem apply_spec (z : Data k T I B) (ok : ∃ I B, Data k T I B)
    (e : Evaluation.ListsAt I d h) (u : 2*d.samples+3 ≤ k)
    (v : Forest.MatchesBoth I d.activeSet k b (α,β) θ)
    (lo : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2) (g : Holds k q η)
    (s : Holds l p d.goal) (t : Holds l a d.diam) (j m : Nat) :
    let n := room I.vertices.length h j m d.pairs d.samples
    let c := Marks.weightWidth k b
    let r := applyPair T k c l h n j m ok d.plan α β p a q (d.entries I θ.1) (d.entries I θ.2)
    r.out = d.candidates I θ.1 θ.2 η m ∧ r.work ≤ applyCost k c l h n j m ∧
      (d.candidates I θ.1 θ.2 η m).length ≤ n := by
  obtain ⟨eq,fit,num,le,pl⟩ := reference_spec e lo ord η j m
  have hi := Rat.le_trans lo ord
  have pr := Mixing.ready_of_both z v lo hi g num j m
  obtain ⟨o,w⟩ := Mixing.read_journal pr.first pr.start
  obtain ⟨o',w'⟩ := Mixing.read_journal pr.last pr.stop
  obtain ⟨r,c⟩ := charges z pr.first e u lo
  obtain ⟨r',c'⟩ := charges z pr.last e u hi
  obtain ⟨y,d₀⟩ := four_sim z r r' s t pr pl le fit.work
  have g₀ := Nat.le_trans d₀ (Nat.mul_le_mul_left _ fit.work)
  have sz := fit.size
  rw [eq] at sz
  simp only [applyPair,Marks.weightWidth,Mixing.instance_eq z ok,o,o']
  exact ⟨y.trans eq,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add w w') c) c') (Nat.mul_le_mul_left _ g₀)) _,sz⟩

end Marked

end Orienteering.Binary
