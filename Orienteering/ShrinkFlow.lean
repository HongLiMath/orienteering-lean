import Orienteering.PortBalance

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E] [DecidableEq V]


def Avoids (all : List (Block V)) (qs : List (V × V)) :=
  ∀ b ∈ all, ∀ e ∈ qs, ¬b.mask e.1 ∧ ¬b.mask e.2

def external (ends : E → V × V) (b : Block V) (e : E) :=
  !(b.mask (ends e).1 && b.mask (ends e).2)

def Outside (ends : E → V × V) (es : List E) (top : List (Block V)) :=
  ∀ b ∈ top, ∀ e ∈ es, external ends b e

theorem internal (bad : ¬external ends b e) : b.mask (ends e).1 ∧ b.mask (ends e).2 := by
  simpa [external] using bad

theorem Avoids.zero (h : Avoids all qs) (m : r ∈ all) : demand qs r.mask = 0 := by
  rw [← Prune.sum_zero qs]
  apply congr_total
  intro e k
  obtain ⟨l,u⟩ := h _ m _ k
  simp only [bit,if_neg l,if_neg u]; grind

theorem flow_mass (ends : E → V × V) (es : List E) (w : E → Rat) (b : Block V) :
    let ds := es.filter (external ends b)
    mass ends es w b = flowAt ends ds w b true + flowAt ends ds w b false := by
  unfold mass flowAt
  induction es with
  | nil => simp only [List.filter_nil,total]; grind
  | cons e es ih =>
    cases h : b.mask (ends e).1 <;> cases k : b.mask (ends e).2 <;>
      simp only [total,List.filter_cons,external,crosses,bit,h,k,Bool.and_false,Bool.false_and,
        Bool.true_and,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,
        Bool.true_eq_false] at * <;> grind

theorem Balance.threshold (bal : Balance ends es top qs w) (nest : Nesting all bs top)
    (avoid : Avoids all qs) (m : r ∈ bs) (mass2 : mass ends es w r = 2) (io : Bool) :
    flowAt ends (es.filter (external ends r)) w r io = 1 := by
  have eq : flux ends es w r.mask = flux ends (es.filter (external ends r)) w r.mask := by
    apply skip_zero
    intro e _ bad
    obtain ⟨l,u⟩ := internal bad
    rw [l,u]; grind
  rw [bal.matchDemand _ (nest.constant m),avoid.zero (nest.live m),flow_diff] at eq
  have z := flow_mass ends es w r
  dsimp only at z
  cases io <;> grind

theorem Outside.shrink (h : Outside ends es top) (I : Instance V) (r : Block V) :
    Outside ends (es.filter (external ends r)) (outer I top r) := by
  intro b m e k
  rcases List.mem_cons.mp m with rfl | m
  · exact (List.mem_filter.mp k).2
  exact h _ (List.mem_filter.mp m).1 _ (List.mem_filter.mp k).1

theorem Balance.shrink (bal : Balance ends es top qs w) (nest : Nesting all bs top)
    (avoid : Avoids all qs) (m : r ∈ bs) (mass2 : mass ends es w r = 2) (I : Instance V) :
    Balance ends (es.filter (external ends r)) (outer I top r) qs w := by
  constructor
  · intro g ok
    have old : ConstantOn top g := by
      intro b mb x y mx my
      obtain ⟨c,k,inc⟩ := Nesting.contains r I mb
      exact ok _ k x y (inc x mx) (inc y my)
    rw [← bal.matchDemand _ old]
    symm
    apply skip_zero
    intro e _ bad
    obtain ⟨l,u⟩ := internal bad
    rw [ok r List.mem_cons_self _ _ l u]; grind
  intro b mb io
  rcases List.mem_cons.mp mb with rfl | mb
  · exact bal.threshold nest avoid m mass2 io
  rw [← bal.unit _ (List.mem_filter.mp mb).1 io]
  symm
  apply skip_zero
  intro e _ bad
  obtain ⟨l,u⟩ := internal bad
  have sep := (nest.beside m mb).flip
  unfold bit
  split <;> simp only [if_neg (sep _ l), if_neg (sep _ u)] <;> grind

end Orienteering.Discount
