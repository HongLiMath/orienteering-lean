import Orienteering.BandSharedList
import Orienteering.BandCensus

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Shared
open Refine Poly
variable {M : V → Bool} {m : Nat}

open Program

def fullWork (I : Instance V) (x y : V) (R : Rat) (k : Nat) :=
  let M := Whole.disk I x (beta R)
  let J := focused I x M
  Param.visits (fun ds =>
    let B := mark x y x y ds
    chargeAt J x B (Whole.zoneOf M B) ds (ticks I.vertices.length)) (demands I x y k)

def innerWork (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  if pos : 0 < R then
    let t := beta R
    let nn := (beta_small pos).1
    Param.visits (fun e : V × V =>
      let J := common I (I.d a) x [e.1,e.2] t nn
      Param.visits (fun ds =>
        let B := mark x y e.1 e.2 ds
        chargeAt J x B (channel I (I.d a) e.1 e.2 t B) ds (ticks I.vertices.length))
          (demands I e.1 e.2 k)) (pairsOf I.vertices I.vertices)
  else 0

def perList (k n : Nat) := Refine.listBound (n*n) k * rateBound n

theorem full_bound (I : Instance V) (x y : V) (R : Rat) (k : Nat) :
    fullWork I x y R k ≤ perList k I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (demand_count I x y k))
  exact fun ds _ => charge_bound (focused I x (Whole.disk I x (beta R))) x _ _ ds

theorem inner_bound (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    innerWork I a R x y k ≤ I.vertices.length*I.vertices.length * perList k I.vertices.length := by
  rw [innerWork]
  split
  next pos =>
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq (pairs_size ..)))
    intro e _
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (demand_count I e.1 e.2 k))
    intro ds _
    let J := common I (I.d a) x [e.1,e.2] (beta R) (beta_small pos).1
    let B := mark x y e.1 e.2 ds
    have h := charge_bound J x B (channel I (I.d a) e.1 e.2 (beta R) B) ds
    rw [show J.vertices = I.vertices from (common_profiles ..).1] at h
    exact h
  exact Nat.zero_le _

def byRadius (I : Instance V) (a b : V) (k : Nat) (R : Rat) :=
  Param.visits (fun i => Param.visits (fun j =>
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Param.visits (fun y => fullWork J (Strip.loc a b i) y R k +
      innerWork J a R (Strip.loc a b i) y k) I.vertices) (Strip.states I)) (Strip.states I)

def radiusCap (k n : Nat) :=
  Strip.space n * (Strip.space n * (n * (perList k n + n*n * perList k n)))

theorem byRadius_bound (I : Instance V) (a b : V) (k : Nat) (R : Rat) :
    byRadius I a b k R ≤ radiusCap k I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro j _
  apply Param.visits_bound
  intro y _
  let J := Cuts.muted I (Scales.regionMask I a i j)
  exact Nat.add_le_add (full_bound J (Strip.loc a b i) y R k)
    (inner_bound J a R (Strip.loc a b i) y k)

theorem radius_poly (k : Nat) : Poly (radiusCap k) := by
  have ph : Poly Strip.space := (constant 2).plus (square.times (constant 2))
  have sheet : Poly (perList k) := (Refine.list_poly (input.times input) k).times rate_poly
  exact ph.times (ph.times (input.times (sheet.plus ((input.times input).times sheet))))

def growthWork (I : Instance V) (a b : V) :=
  Param.visits (fun z : V × V =>
    Param.visits (byRadius I z.1 z.2 (extraSlots/2+1)) (Grid.radii I)) (queries I a b)

theorem growth_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      growthWork I a b ≤ C*(I.vertices.length+1)^d := by
  have p := (input.times (constant 2)).times
    ((input.times input).times (radius_poly (extraSlots/2+1)))
  obtain ⟨C,d,h⟩ := p
  refine ⟨C,d,?_⟩
  intro V _ I x y
  refine Nat.le_trans ?_ (h I.vertices.length)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => byRadius_bound I z.1 z.2 _ R

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + growthWork I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := uniform_inspections
  obtain ⟨D,e,q⟩ := growth_bound
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩

end Shared

end Orienteering.Discount.Carve.Band.Boundary
