import Orienteering.Payment

/-! Mandatory crossings on a comparison walk. Each endpoint contributes
zero or one according to its side of a cut. If the walk visits both
sides and ends on its starting side it must cross at least twice. -/
namespace Orienteering.Prune.Path
open DP Classical
noncomputable section
variable {V : Type} {xs : List V} {u v : V}

def steps (u v : V) : List V → Pairs V
  | [] => [(u,v)]
  | x::xs => (u,x)::steps x v xs

def vertices (u v : V) (xs : List V) : Region V := fun x => x ∈ route u v xs

def indicator (D : Region V) (e : V × V) : Rat := if D e.1 ↔ D e.2 then 0 else 1
def count (D : Region V) := total (indicator D)

theorem steps_split (u x v : V) (ys zs : List V) :
    steps u v (ys ++ x :: zs) = steps u x ys ++ steps x v zs := by
  induction ys generalizing u with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append,steps,ih]

theorem count_split (D : Region V) (es fs : Pairs V) :
    count D (es ++ fs) = count D es + count D fs := by
  induction es with
  | nil => exact (Rat.zero_add _).symm
  | cons e es ih =>
    change indicator D e + count D (es ++ fs) = indicator D e + count D es + _
    rw [ih,Rat.add_assoc]

theorem monotone (D : Region V) {es fs : Pairs V} (sub : es.Sublist fs) :
    count D es ≤ count D fs := by
  unfold count
  induction sub with
  | slnil => exact Rat.le_refl
  | cons e _ ih =>
    rw [total]
    have : 0 ≤ indicator D e := by unfold indicator; split <;> decide
    grind
  | cons₂ e _ ih => rw [total,total]; grind

theorem end_crossing (D : Region V) (u v : V) (xs : List V) :
    indicator D (u,v) ≤ count D (steps u v xs) := by
  induction xs generalizing u with
  | nil => simp only [steps,count,total,Rat.add_zero]; exact Rat.le_refl
  | cons x xs ih =>
    specialize ih x
    change _ ≤ indicator D (u,x) + count D (steps x v xs)
    simp only [indicator] at ih ⊢
    split <;> split <;> split at ih <;> grind

theorem detour (D : Region V) (same : D u ↔ D v) {z : V}
    (member : vertices u v xs z) (other : ¬(D u ↔ D z)) :
    2 ≤ count D (steps u v xs) := by
  have m : z ∈ xs := by
    simp only [vertices,route,List.mem_cons,List.mem_append] at member
    grind
  obtain ⟨ys,zs,rfl⟩ := List.mem_iff_append.mp m
  rw [steps_split,count_split]
  have a := end_crossing D u z ys
  have b := end_crossing D z v zs
  have other' : ¬(D z ↔ D v) := by grind
  simp only [indicator,if_neg other,if_neg other'] at a b
  grind

def common (X : Region V) (d : Atom V) := if Sub X d.cell then d.price else 0
def separation (u v : V) (d : Atom V) := indicator d.cell (u,v) * d.price
def forced (X : Region V) (u v : V) (d : Atom V) :=
  2 * paid X d - 2 * common X d - separation u v d

theorem mandatory (u v : V) (xs : List V) (d : Atom V) :
    forced (vertices u v xs) u v d ≤ count d.cell (steps u v xs) * d.price := by
  let X := vertices u v xs
  have start : X u := .head _
  have endv : X v := .tail _ (List.mem_append.mpr (.inr (.head _)))
  have pos := d.nonneg
  have bound := Rat.mul_le_mul_of_nonneg_right (end_crossing d.cell u v xs) pos
  change 2 * paid X d - 2 * common X d - separation u v d ≤ _
  unfold paid common separation
  by_cases side : d.cell u ↔ d.cell v
  · simp only [indicator,if_pos side,Rat.zero_mul] at bound ⊢
    by_cases all : Sub X d.cell
    · have hit : hits X d.cell := ⟨u,start,all start⟩
      rw [if_pos all,if_pos hit]
      grind
    rw [if_neg all]
    split
    · next hit =>
      have w : ∃ z, X z ∧ ¬(d.cell u ↔ d.cell z) := by
        by_cases hu : d.cell u
        · apply Classical.byContradiction
          intro no
          apply all
          intro z m
          exact Classical.byContradiction (fun h => no ⟨z,m,by grind⟩)
        · obtain ⟨z,m,c⟩ := hit
          exact ⟨z,m,by grind⟩
      obtain ⟨z,m,h⟩ := w
      have := Rat.mul_le_mul_of_nonneg_right (detour d.cell side m h) pos
      grind
    · grind
  · simp only [indicator,if_neg side,Rat.one_mul] at bound ⊢
    split <;> split <;> grind

def extra (es : Pairs V) (d : Atom V) :=
  if 2 ≤ count d.cell es then (count d.cell es - 2) * d.price else 0

theorem excess_crossing {es : Pairs V} (sub : es.Sublist (steps u v xs)) (d : Atom V) :
    extra es d ≤ count d.cell (steps u v xs) * d.price - forced (vertices u v xs) u v d := by
  have pos := d.nonneg
  rw [extra]
  split
  · have c := Rat.mul_le_mul_of_nonneg_right (monotone d.cell sub) pos
    have f : forced (vertices u v xs) u v d ≤ 2*d.price := by
      have nn : 0 ≤ separation u v d := by
        unfold separation indicator
        split <;> grind
      unfold forced paid common
      split <;> split <;> grind
    have decomp (x y : Rat) : (x-2)*y = x*y - 2*y := by grind
    rw [decomp]
    grind
  · have := mandatory u v xs d
    grind

end
end Orienteering.Prune.Path
