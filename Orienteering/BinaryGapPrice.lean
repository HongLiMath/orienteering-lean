import Orienteering.BinaryChosenArc

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}
variable {tree nextTree : Wood V} {rules levels : List (V → Bool)}
    {xs ys : List V} {x₀ y₀ : V}
variable {edge t₀ : V × V} {allowed : V × V → Bool}

def toll (T : Tables V) (k j : Nat) (allowed : V × V → Bool) (edge a : V × V) :=
  let r := lookup k edge T.dist
  let s := lookup k a T.dist
  let t := radd (k+1+1) r.out (input 0 1)
  (⟨if allowed a then s.out else t.out,r.work+s.work+t.work+j+8⟩ : Eval _)

def tollCost (k j : Nat) := readCost k+readCost k+addCost (k+1+1)+j+8

theorem toll_spec (a : Data k T I B) (j : Nat) (allowed : V × V → Bool) (edge : V × V) :
    ArcEval (k+1) (tollCost k j) (toll T k j allowed edge) (Discount.Gap.toll I allowed edge) := by
  intro e
  have t := a.dist_holds edge.1 edge.2
  have s := a.dist_holds e.1 e.2
  simp only [toll,tollCost,Discount.Gap.toll,Discount.metric]
  constructor
  · split
    · exact s.mono (Nat.le_succ _)
    · exact t.add (Holds.of_input (Size.one 0)) (Nat.le_refl _)
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (a.dist_work ..) (a.dist_work ..)) (radd_work ..)) _) _

def detour (T : Tables V) (k n j i : Nat) (allowed : V × V → Bool) (e : V × V) :=
  let t := makeColumn k (k+1) n (toll T k j allowed e) T.vertices e.2 i
  let a := readPath k t.out e.1
  (⟨a.out,t.work+a.work+6⟩ : Eval _)

theorem detour_spec (a : Data k T I B) (r : i ≤ n) (j : Nat)
    (allowed : V × V → Bool) (e : V × V) :
    let z := detour T k n j i allowed e
    z.out = Discount.Gap.routeEdge I allowed i e ∧
    z.work ≤ solveCost k (k+1) (tollCost k j) n ∧ z.out.length ≤ n+1 := by
  obtain ⟨u,v⟩ := column_spec a.size (toll_spec a j allowed e) r e.2
  obtain ⟨d,t⟩ := u.read a.size e.1
  have s := Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_right _ r) _)
  simp only [detour,a.vertices,d,Discount.Gap.routeEdge]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add s t) _,
    Nat.le_trans (Discount.solve_spec ..).2 (Nat.succ_le_succ r)⟩
end Mixing

end Orienteering.Binary
