import Orienteering.BandTreePrice
import Orienteering.BandSourceEnd

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

variable {goal : Rat}

/-- These lower bounds apply to every choice of representatives and
every ordering of the edges of a tree joining them. There is no tree
search in the algorithm. -/
def DistanceTest (I J : Instance V) (a x y : V) (M : V → Bool) (qs : List (V × V))
    (m : Nat) (goal : Rat) :=
  let ds := requests x y qs
  let B := mark x y x y ds
  let Z := zoneOf M B
  let f := level J B x Z ds (m+1)
  ∀ r ∈ rates J B x m,
    let fs := (Growth.run J B r).periods
    let H := arcs (solve J x B r Z ds (m+1))
    let name := (seed J H).name
    name x = name y ∧ ((qs.map Prod.snd).map name).Perm ((qs.map Prod.fst).map name) ∧
    ∀ vs c, Covers J B H vs → TreeCost J B vs c →
      (goal ≤ f r → ∀ l, l = r ∨ Consecutive (rates J B x m) l r →
        remaining I a x y qs H < 4*l*(f r-goal) + 2*c) ∧
      (f r < goal → ∀ rule ∈ rules H fs, goal ≤ value J (larger J H fs rule) →
        remaining I a x y qs H < 4*time fs+2*c)

private theorem dist_bound {u b e p t c : Rat}
    (charge : u < e + 4*(p-t)) (le : 2*(p-t) ≤ c) (eq : b = e+2*c) :
    u < b := by grind

private theorem time_bound {u p t c : Rat}
    (charge : u < 4*p) (le : 2*(p-t) ≤ c) : u < 4*t+2*c := by grind

theorem Necessary.distance (p : Necessary I J a x y M qs m goal) :
    DistanceTest I J a x y M qs m goal := by
  unfold DistanceTest
  intro ds B Z f r mem fs H name
  obtain ⟨pair,_,test⟩ := p r mem
  obtain ⟨same,perm⟩ := components J pair
  refine ⟨same,perm,?_⟩
  intro vs c cover tree
  have hist := (record J B (nonneg_rates J B x mem)).1
  have price := tree.bound hist
  obtain ⟨a,b⟩ := test vs cover
  exact ⟨fun high l choice => dist_bound (a high l choice) price rfl,
    fun low rule mr high => time_bound (b low rule mr high) price⟩

theorem Necessary.separate (p : Necessary I J a x y M qs m goal) :
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    let f := level J B x Z ds (m+1)
    ∀ r ∈ rates J B x m, goal ≤ f r →
      ∀ l, l = r ∨ Consecutive (rates J B x m) l r →
      4*l*(f r-goal) ≤ Transport.span I qs/8 →
      let name := (seed J (arcs (solve J x B r Z ds (m+1)))).name
      ∃ e ∈ qs, ∃ d ∈ qs, name e.2 = name d.1 ∧ name e.2 ≠ name x ∧ name e.2 ≠ name y := by
  intro ds B Z f r mem high l choice le name
  obtain ⟨u,mu,apart⟩ := p.disconnected r mem high l choice le
  have pair := (p r mem).1
  have same := (components J pair).1
  obtain ⟨⟨e,me,a⟩,⟨d,md,b⟩⟩ := component_of_source J pair _ mu apart
  exact ⟨e,me,d,md,a.trans b.symm,fun eq => apart (a.symm.trans eq),
    fun eq => apart ((a.symm.trans eq).trans same.symm)⟩

end Whole

end Orienteering.Discount.Carve.Band.Boundary
