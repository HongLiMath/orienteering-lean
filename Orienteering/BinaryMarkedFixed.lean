import Orienteering.BinaryMarkedCell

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
variable {a₀ : Fields.Numbers} {lab : DP.Labels V} {ports : List (Loops.Port V)}

theorem many_exact {X Y : Type} {f : X → Eval (List Y)} {g : X → List Y} {xs : List X}
    (l : xs.length ≤ n)
    (e : ∀ x, (f x).out = g x ∧ (f x).work ≤ c ∧ (g x).length ≤ m) :
    (many f xs).out = xs.flatMap g ∧ (many f xs).work ≤ manyCost n c m ∧
      (xs.flatMap g).length ≤ n*m := by
  have h : (many f xs).out = xs.flatMap g := by
    rw [many_out,show (fun x => (f x).out) = g from funext fun x => (e x).1]
  obtain ⟨a,b⟩ := many_bound (f:=f) (m:=c) (k:=m) l
    (fun x _ => ⟨(e x).2.1,by rw [(e x).1];exact (e x).2.2⟩)
  rw [h] at b
  exact ⟨h,a,b⟩

def fixed (T : Tables V) (n k m t i N b : Nat) (a : Fields.Numbers)
    (orig : V) (lab : DP.Labels V) (ok : Prepared T n k t a orig lab) :=
  let ids := List.range b
  let z := many (fun x => many (fun y =>
    many (cell T n k m t i N b a orig lab ok x y) T.vertices) ids) ids
  (⟨z.out,z.work+32*(b+1)⟩ : Eval _)

def fixedCost (cfg : Landmarks.Config) (n k b : Nat) :=
  let r := cfg.walkCount n
  let u := manyCost n (cellCost cfg n k b) r
  manyCost b (manyCost b u (n*r)) (b*(n*r))+32*(b+1)

theorem fixed_spec (z : Data k T I B) (a : Fields.Correct k I R cfg a₀)
    (wp : 0 < cfg.width) (orig v : V)
    (s : ∀ x ∈ ports, x.past.length ≤ I.vertices.length) (t : ports.length+2 ≤ b)
    (ok : Prepared T I.vertices.length k cfg.k a₀ orig (stateLabels T.vertices orig v ports)) :
    let n := I.vertices.length
    let l := stateLabels T.vertices orig v ports
    let y := fixed T n k (cfg.ticks n) cfg.k cfg.idx cfg.n (ports.length+2) a₀ orig l ok
    y.out = cfg.fixedAt I orig v R ports ∧ y.work ≤ fixedCost cfg n k b := by
  let lab := stateLabels T.vertices orig v ports
  have l : ∀ i, (lab.past i).length ≤ k := by
    unfold lab
    rw [z.labels_eq]
    exact past_size s z.size orig v
  have e : (List.range (ports.length+2)).length ≤ b := by rw [List.length_range];exact t
  have count : T.vertices.length ≤ I.vertices.length := Nat.le_of_eq (congrArg List.length z.vertices)
  have d := many_exact e (fun i => many_exact e (fun j => many_exact count
    (fun x => cell_spec z a orig l wp ok t i j x)))
  refine ⟨d.1.trans ?_,Nat.add_le_add d.2.1 (Nat.mul_le_mul_left _ (Nat.succ_le_succ t))⟩
  unfold lab
  rw [z.labels_eq,z.vertices]
  rfl

end Marked

end Orienteering.Binary
