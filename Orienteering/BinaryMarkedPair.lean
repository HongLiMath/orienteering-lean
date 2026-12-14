import Orienteering.BinaryMarkedApply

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

def goalWidth (k i : Nat) := i+500+k

def pair (T : Tables V) (k b h j m i N t : Nat) (ok : ∃ I B, Data k T I B)
    (u v : V) (g : Landmarks.Guess V) (p a q : Fraction) (π : Fraction × Fraction) :=
  let n := room T.vertices.length h j m N t
  let c := Marks.weightWidth k b
  let l := goalWidth k i
  let r := Forest.both T k b (Fields.pins u v g) π
  let s := Marks.entries T k b N u v g.u g.v g.marks p a π.1 ok
  let y := Marks.entries T k b N u v g.u g.v g.marks p a π.2 ok
  let w := Geometry.times l i ⟨p,0⟩
  let d := Geometry.times l 500 ⟨p,0⟩
  let z := applyPair T k c l h n j m ok (Landmarks.plan u u v 0 1)
    r.out.1 r.out.2 w.out d.out q s.out y.out
  (⟨z.out,r.work+s.work+y.work+w.work+d.work+z.work+20*(k+1)⟩ : Eval _)

def pairCost (n k b h j m i N t : Nat) :=
  let e := Marks.entriesCost k b n N
  let l := goalWidth k i
  let w := Geometry.timesCost l 0
  Forest.bothCost k b+e+e+w+w+
    applyCost k (Marks.weightWidth k b) l h (room n h j m N t) j m+20*(k+1)

theorem pair_spec (z : Data k T I 0) (ok : ∃ I B, Data k T I B)
    (e : Evaluation.ListsAt I (g.taskOf cfg u v) h) (y : 2*cfg.k+5 ≤ k)
    (r : Holds k p cfg.width) (s : Holds k a (Accuracy.extent I cfg.width))
    (f : Holds k q η) (x : Forest.Two b π θ) (lo : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (j m : Nat) :
    let z₀ := pair T k b h j m cfg.idx cfg.n cfg.k ok u v g p a q π
    let z₁ := Evaluation.taskPair I (g.taskOf cfg u v) η h j m θ
    z₀.out = z₁.out ∧ z₀.work ≤ pairCost I.vertices.length k b h j m cfg.idx cfg.n cfg.k ∧
    z₁.out.length ≤ Evaluation.taskPairCost cfg.n cfg.k I.vertices.length h j m := by
  let d := g.taskOf cfg u v
  have len : g.marks.length ≤ 2*cfg.k+1 := e.anchors
  have hi := Rat.le_trans lo ord
  obtain ⟨o,t⟩ := Forest.both_spec z (Fields.pin_spec (cfg:=cfg) len y u v) x
  obtain ⟨a₀,c₀⟩ := Marks.entries_spec z r s x.1 lo ok u v g.u g.v len y cfg.n
  obtain ⟨a₁,c₁⟩ := Marks.entries_spec z r s x.2 hi ok u v g.u g.v len y cfg.n
  let l := goalWidth k cfg.idx
  have l₀ : cfg.idx+k ≤ l := by unfold l goalWidth;omega
  have l₁ : 500+k ≤ l := by unfold l goalWidth;omega
  have v₀ := ((Lanes.base r).times (Nat.le_refl _) l₀).bound l₀
  have v₁ := ((Lanes.base r).times (Nat.le_refl _) l₁).bound l₁
  have sm : 2*d.samples+3 ≤ k := by change 2*cfg.k+3 ≤ k;omega
  obtain ⟨w,c,_⟩ := apply_spec z ok e sm o lo ord f v₀.number v₁.number j m
  have eq := Evaluation.task_pair_eq I d η h j m θ
  have len₀ := (Evaluation.task_pair_le e lo ord η j m).size
  simp only [pair,z.vertices,a₀,a₁]
  exact ⟨w.trans eq.symm,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add t c₀) c₁) v₀.work) v₁.work) c) _,len₀⟩

end Marked

end Orienteering.Binary
