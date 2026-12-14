import Orienteering.BinaryWindowDeliver

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}
variable {ps : List (Part V)} {dev : V → Rat} {gap : V × V → Gap.Slot V} {offset : Rat}
    {jobs₀ : List (Group V)} {d₀ : Layout V} {sched : Movement.Schedule V}
    {plan : Carve.Plan V}
open Growth.Completion.Restricted.Series.Loops
open Evaluation (Request prepareItem)
variable {s₀ : Settings V} {L : DP.Labels V} {α ω : Nat} {req : Request V}
variable {gs : List (Guess V)} {ports : List (Growth.Completion.Restricted.Series.Loops.Port V)} {us : List (Queries.Packet V)}
    {rs : List (Request V)} {r₀ : V} {ρ : Rat}

theorem many_mono {a b c u v z : Nat} (x : a ≤ u) (y : b ≤ v) (h : c ≤ z) :
    manyCost a b c ≤ manyCost u v z :=
  Nat.add_le_add_right (Nat.mul_le_mul x
    (Nat.add_le_add y (Nat.mul_le_mul_left 4 (Nat.add_le_add_right h 1)))) _

theorem all_mono (par : Parameters) (k w n : Nat) (x : m ≤ l) :
    allCost par k w n m ≤ allCost par k w n l := by
  have h : guessCost par k w n m ≤ guessCost par k w n l :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 64 (Nat.add_le_add_right x 1)) _
  have b := many_mono (Nat.le_refl n) h (Nat.le_refl (count par n))
  have t := many_mono x b (Nat.le_refl (n*count par n))
  have u := many_mono x t (Nat.mul_le_mul_right (n*count par n) x)
  exact Nat.add_le_add (Nat.add_le_add_left u _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right x 1))
def execute (par : Parameters) (T : Tables V) (k : Nat) (o y : V) (p q : Fraction)
    (ports : List (Growth.Completion.Restricted.Series.Loops.Port V))
    (ok : Sound (precision par T.vertices.length k) (fromPorts par T k o y p q ports).out) :=
  let u := fromPorts par T k o y p q ports
  let r := deliver par T.vertices.length k p u.out ok
  (⟨r.out,u.work+r.work+8*(T.vertices.length+ports.length+1)⟩ : Eval _)

def execCost (par : Parameters) (n k : Nat) :=
  let w := precision par n k
  let m := stateBound par n
  allCost par k w n m+deliveryCost par n w+8*(n+m+1)

theorem execute_spec (d : Data k T I B) (v : Holds k p g) (a : Holds k q β)
    (par : Parameters) (o y : V) (ρ : Rat) (nn : 0 ≤ β)
    (ok : Sound (precision par T.vertices.length k)
      (fromPorts par T k o y p q (build par I o y g β ρ nn).ports).out) :
    let z := execute par T k o y p q (build par I o y g β ρ nn).ports ok
    z.out = Evaluation.emitted (build par I o y g β ρ nn) ∧
    z.work ≤ execCost par I.vertices.length k := by
  have u := from_ports d v a par o y ρ nn
  have sz := (book_size par I o y g ρ nn).1
  have c := Nat.le_trans u.work (all_mono par _ _ _ sz)
  have len := Nat.le_trans (Nat.le_add_right _ 2) sz
  unfold execute
  generalize ht : T.vertices.length = n at ok ⊢
  have eq : n = I.vertices.length := ht.symm.trans (congrArg List.length d.vertices)
  clear ht
  subst n
  obtain ⟨e,r⟩ := deliver_spec v par I o y ρ nn u.valid ok
  exact ⟨e,Nat.add_le_add (Nat.add_le_add c r)
    (Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.add_le_add_left len _)))⟩

end Windows

end Orienteering.Binary
