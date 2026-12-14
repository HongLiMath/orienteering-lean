import Orienteering.Slack

/-! The variation on exterior steps. Each separating price pays for
the first crossing directly. Further crossings use the exterior slack
only, even if an enlarged subpath has many internal crossings. -/
namespace Orienteering.Prune.Path
open DP Classical
noncomputable section
variable {A V : Type} {u v : V} {xs : List V} {ins outs : Pairs V}

theorem sum_append (f : A → Rat) (as bs : List A) :
    total f (as++bs) = total f as + total f bs := by
  induction as with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append,total,ih,Rat.add_assoc]

theorem sum_perm (f : A → Rat) {as bs : List A} (perm : as.Perm bs) :
    total f as = total f bs := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => simp only [total]; grind
  | trans _ _ ih jk => exact ih.trans jk

theorem count_nonneg (D : Region V) (es : Pairs V) : 0 ≤ count D es :=
  monotone D (List.nil_sublist es)

def sepPart (u v : V) (a : Atom V) : Atom V :=
  ⟨a.cell, separation u v a, by
    have := a.nonneg
    unfold separation indicator
    split <;> grind⟩

theorem atom_bound (sub : ins.Sublist (steps u v xs))
    (split : (ins++outs).Perm (steps u v xs)) (a : Atom V) :
    count a.cell outs * separation u v a ≤
      separation u v a + (count a.cell (steps u v xs)*a.price -
        forced (vertices u v xs) u v a) - extra ins a := by
  have pos := a.nonneg
  by_cases side : a.cell u ↔ a.cell v
  · have f := excess_crossing sub a
    simp only [separation,indicator,if_pos side,Rat.zero_mul,Rat.mul_zero]
    grind
  have s : separation u v a = a.price := by
    simp only [separation,indicator,if_neg side,Rat.one_mul]
  have balance : count a.cell ins + count a.cell outs = count a.cell (steps u v xs) := by
    rw [← count_split]
    exact sum_perm _ split
  have eq := congrArg (fun x => x * a.price) balance
  change (count a.cell ins + count a.cell outs)*a.price = _ at eq
  rw [Rat.add_mul] at eq
  have cap : forced (vertices u v xs) u v a ≤ a.price := by
    rw [forced,s]
    unfold paid common
    split <;> split <;> grind
  have small : extra ins a ≤ count a.cell ins * a.price := by
    rw [extra]
    split
    · have id (x y : Rat) : (x-2)*y = x*y-2*y := by grind
      rw [id]
      grind
    · exact Rat.mul_nonneg (count_nonneg _ _) pos
  rw [s]
  grind

theorem sep_load (sub : ins.Sublist (steps u v xs))
    (split : (ins++outs).Perm (steps u v xs)) (ds : List (Atom V)) :
    total (load (ds.map (sepPart u v))) outs ≤ total (separation u v) ds +
       total (fun a => count a.cell (steps u v xs)*a.price - forced (vertices u v xs) u v a) ds -
       total (extra ins) ds := by
  rw [charge]
  induction ds with
  | nil => simp only [List.map_nil,total]; grind
  | cons a ds ih =>
    have le := atom_bound sub split a
    simp only [List.map_cons,total]
    change count a.cell outs * separation u v a + _ ≤ _
    grind

/-- The levels can be given as a finite partition of the coordinate
range into bands on which the cut does not change. Their prices are
their widths. -/
def Dominated (d : V → V → Rat) (ds levels : List (Atom V)) (u v : V) (outs : Pairs V) :=
  ∀ e ∈ outs, load levels e ≤ load (ds.map (sepPart u v)) e + unpaid d ds e

theorem variation {d : V → V → Rat} {ds levels : List (Atom V)}
    (sub : ins.Sublist (steps u v xs))
    (split : (ins++outs).Perm (steps u v xs))
    (edge : Dominated d ds levels u v outs) :
    total (fun a => count a.cell outs * a.price) levels ≤
      total (separation u v) ds + slack d ds u v xs - inside d ds ins := by
  have ex := compare_sum (load levels)
    (fun e => load (ds.map (sepPart u v)) e + unpaid d ds e) outs edge
  rw [add_sum,charge] at ex
  have unpaid_split := sum_perm (unpaid d ds) split
  rw [sum_append] at unpaid_split
  have := sep_load sub split ds
  rw [slack,inside]
  grind

end
end Orienteering.Prune.Path
