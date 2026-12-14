import Orienteering.RefineBound

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

/-- Blocks met by a previously kept path are no longer eligible. Only
the discount test changes. The permitted vertices stay the same. -/
def visited (H : Pairs V) (v : V) :=
  H.any fun e => decide (v = e.1 ∨ v = e.2)

def reduce (Z : Zone V) (H : Pairs V) : Zone V :=
  {Z with vet := fun v => Z.vet v && !visited H v}

def available (bs : List (Block V)) (H : Pairs V) :=
  bs.filter fun b => !touches b H

def table (I : Instance V) (Z : Zone V) (fs : List (Frame V)) :=
  (increments fs).filter (Zone.acceptsBlock I Z)

def Terminals (Z : Zone V) (e : V × V) :=
  ¬ Z.vet e.1 ∧ ¬ Z.vet e.2

theorem accepted (I : Instance V) (Z : Zone V) (H : Pairs V) (b : Block V) :
    Zone.acceptsBlock I (reduce Z H) b = true ↔
      Zone.acceptsBlock I Z b = true ∧ touches b H = false := by
  constructor
  · intro ok
    have h := Zone.accepts_iff.mp ok
    constructor
    · apply Zone.accepts_iff.mpr
      intro v m
      obtain ⟨a,c,d⟩ := h v m
      exact ⟨a,(Bool.and_eq_true _ _ |>.mp c).1,d⟩
    apply Bool.eq_false_iff.mpr
    intro u
    obtain ⟨e,m,hb⟩ := List.any_eq_true.mp u
    have no (v : V) (inB : b.mask v = true) (eq : v = e.1 ∨ v = e.2) : False := by
      have off := (Bool.and_eq_true ..).mp (h v inB).2.1
      have yes : visited H v = true := List.any_eq_true.mpr ⟨e,m,decide_eq_true eq⟩
      simp [yes] at off
    rcases (Bool.or_eq_true ..).mp hb with l|r
    · exact no _ l (.inl rfl)
    exact no _ r (.inr rfl)
  rintro ⟨a,off⟩
  apply Zone.accepts_iff.mpr
  intro v h
  obtain ⟨l,r,d⟩ := Zone.accepts_iff.mp a v h
  refine ⟨l,(Bool.and_eq_true ..).mpr ⟨r,?_⟩,d⟩
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro vis
  obtain ⟨e,m,eq⟩ := List.any_eq_true.mp vis
  have hit : touches b H = true := by
    apply List.any_eq_true.mpr
    refine ⟨e,m,?_⟩
    rcases of_decide_eq_true eq with rfl | rfl <;> simp [h]
  rw [hit] at off
  contradiction

theorem usable (I : Instance V) (fs : List (Frame V)) (t : Terminals Z e) (H : Pairs V) :
    Zone.pool I (reduce Z H) fs [e] = available (table I Z fs) H := by
  simp only [Zone.pool,eligible,available,table,List.filter_filter]
  apply congrArg (fun f => (increments fs).filter f)
  funext b
  have h := accepted I Z H b
  have fr (a : Zone.acceptsBlock I Z b) : free [e] b := by
    have m := Zone.accepts_iff.mp a
    have l := t.1
    have r := t.2
    simp only [free,List.all_cons,List.all_nil,Bool.and_true]
    have nl : b.mask e.1 = false := Bool.eq_false_iff.mpr (fun q => l (m _ q).2.1)
    have nr : b.mask e.2 = false := Bool.eq_false_iff.mpr (fun q => r (m _ q).2.1)
    simp [nl,nr]
  grind

end Orienteering.Discount.Landmark
