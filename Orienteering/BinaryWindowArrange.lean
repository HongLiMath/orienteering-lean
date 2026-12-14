import Orienteering.BinaryWindowPresence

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

theorem base_spec (d : I.vertices.length ≤ k) (z : Bounded m l guess) (s₀ : Settings V) :
    let u := base k I.vertices (Queries.encodeLayout I.vertices (board s₀ I guess))
    Forest.Flags k u.out (Regions.base (board s₀ I guess)) ∧ u.work ≤ baseCost k m := by
  have r : (board s₀ I guess).groups.length ≤ m*m :=
    Nat.le_trans (Evaluation.dimensions (anchors:=guess.anchors) s₀ I z.2.2.2).1
      (Nat.mul_le_mul_right _ z.2.2.1)
  obtain ⟨a,b⟩ := Geometry.choose_spec (presence_spec d r) d
  have f : (flatten (Queries.encodeLayout I.vertices (board s₀ I guess))).work ≤ flatCost m :=
    Nat.le_trans (flatten_work I s₀.g s₀.D s₀.H guess.anchors I.vertices
      (Carve.Band.Boundary.slot s₀.p s₀.x s₀.y s₀.β) s₀.y s₀.p (correction s₀ I) z.2.2.2)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ z.2.2.1) 1)
  simp only [base,flatten_out,a]
  exact ⟨Forest.flags_list d _,Nat.add_le_add_right (Nat.add_le_add f b) _⟩

def arrange (par : Parameters) (T : Tables V) (k : Nat) (p : Fraction) (u : Guess V) :=
  let y := schedule par T k p u.anchors u.steps
  let b := base k T.vertices y.out
  (⟨(y.out,b.out),y.work+b.work+6⟩ : Eval _)

def arrangeCost (par : Parameters) (k : Nat) :=
  schedCost par k+baseCost k par.M+6

theorem arrange_spec (d : Data k T I B) (v : Holds k p s₀.g) (z : Bounded par.M par.U guess)
    (e : par.D = s₀.D) (t : par.H = s₀.H) :
    let y := arrange par T k p guess
    Movement.Follows k y.out.1 (board s₀ I guess) ∧
    Forest.Flags k y.out.2 (Regions.base (board s₀ I guess)) ∧ y.work ≤ arrangeCost par k := by
  obtain ⟨a,b⟩ := schedule_spec d v z.1 z.2.2.2
    (Carve.Band.Boundary.slot s₀.p s₀.x s₀.y s₀.β) s₀.y s₀.p (correction s₀ I)
  rw [e,t] at a
  have r : (schedule par T k p guess.anchors guess.steps).out =
      Queries.encodeLayout I.vertices (board s₀ I guess) := a
  have u := Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_right _ z.2.2.1) 1)
  obtain ⟨f,c⟩ := base_spec d.size z s₀
  simp only [arrange,d.vertices,r]
  exact ⟨Queries.schedule d.size _,f,Nat.add_le_add_right (Nat.add_le_add u c) _⟩

end Windows

end Orienteering.Binary
