import Orienteering.Crossings

/-! Compute the comparison-path identity and interior slack from the
actual edge occurrences. The selected interior edges form a sublist,
so an edge occurrence cannot be charged to two windows. -/
namespace Orienteering.Prune.Path
open DP Classical
noncomputable section
variable {V A : Type}

def load (ds : List (Atom V)) (e : V × V) :=
  total (fun d => indicator d.cell e * d.price) ds

def unpaid (d : V → V → Rat) (ds : List (Atom V)) (e : V × V) := d e.1 e.2 - load ds e

def slack (d : V → V → Rat) (ds : List (Atom V)) (u v : V) (xs : List V) :=
  total (unpaid d ds) (steps u v xs) +
  total (fun a => count a.cell (steps u v xs)*a.price - forced (vertices u v xs) u v a) ds

def inside (d : V → V → Rat) (ds : List (Atom V)) (es : Pairs V) :=
  total (unpaid d ds) es + total (extra es) ds

theorem add_sum (f g : A → Rat) (xs : List A) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total,ih]; grind

theorem charge (ds : List (Atom V)) (es : Pairs V) :
    total (load ds) es = total (fun a => count a.cell es * a.price) ds := by
  induction es with
  | nil =>
    induction ds with
    | nil => rfl
    | cons a ds ih =>
      simp only [count,total] at ih ⊢
      grind
  | cons e es ih =>
    change load ds e + total (load ds) es =
      total (fun a => (indicator a.cell e + count a.cell es)*a.price) ds
    rw [ih]
    simp only [Rat.add_mul]
    rw [add_sum]
    rfl

theorem compulsory (X : Region V) (u v : V) (ds : List (Atom V)) :
    total (forced X u v) ds =
      2*total (paid X) ds - 2*total (common X) ds - total (separation u v) ds := by
  induction ds with
  | nil => simp only [total]; grind
  | cons a ds ih => simp only [total,ih]; rw [forced]; grind

theorem comparison (d : V → V → Rat) (ds : List (Atom V)) (u v : V) (xs : List V) :
    total (fun e => d e.1 e.2) (steps u v xs) =
      2*total (paid (vertices u v xs)) ds - 2*total (common (vertices u v xs)) ds -
        total (separation u v) ds + slack d ds u v xs := by
  rw [← compulsory,slack,sum_sub]
  unfold unpaid
  rw [sum_sub,charge]
  grind

theorem compare_sum (f g : A → Rat) (xs : List A) (ineq : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ineq
    specialize ih t
    rw [total,total]
    grind

theorem sub_sum (f : A → Rat) {xs ys : List A} (sub : xs.Sublist ys)
    (pos : ∀ y ∈ ys, 0 ≤ f y) : total f xs ≤ total f ys := by
  induction sub with
  | slnil => exact Rat.le_refl
  | cons x _ ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp pos
    specialize ih t
    rw [total]
    grind
  | cons₂ x _ ih =>
    specialize ih (List.forall_mem_cons.mp pos).2
    rw [total,total]
    grind

theorem interior_le (d : V → V → Rat) (ds : List (Atom V)) {u v : V}
    {xs : List V} {es : Pairs V} (sub : es.Sublist (steps u v xs))
    (feasible : ∀ e ∈ steps u v xs, load ds e ≤ d e.1 e.2) :
    inside d ds es ≤ slack d ds u v xs := by
  have left := sub_sum (unpaid d ds) sub (by
    intro e m
    have := feasible e m
    rw [unpaid]
    grind)
  have right := compare_sum (extra es)
    (fun a => count a.cell (steps u v xs)*a.price - forced (vertices u v xs) u v a)
    ds (fun a _ => excess_crossing sub a)
  unfold inside slack
  grind

theorem pay_eq (I : Instance V) (rows : V → List (Atom V)) (X : Region V) :
    total (paid X) (I.vertices.flatMap rows) = priceOn I rows X := by
  have app (xs ys : List (Atom V)) :
      total (paid X) (xs++ys) = total (paid X) xs + total (paid X) ys := by
    induction xs with
    | nil => exact (Rat.zero_add _).symm
    | cons x xs ih => simp only [List.cons_append,total,ih,Rat.add_assoc]
  unfold priceOn
  generalize I.vertices = vs
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.flatMap_cons,app,ih,total]

/-- d can be a modified metric, and the walk may use inserted vertices.
The row index set must enumerate the vertices of this instance. -/
def Computed (I : Instance V) (rows : V → List (Atom V)) (X : Region V)
    (L C U Ω Ωi : Rat) : Prop :=
  let ds := I.vertices.flatMap rows
  ∃ (d : V → V → Rat) (u v : V) (xs : List V) (es : Pairs V), X = vertices u v xs ∧ es.Sublist (steps u v xs) ∧
    (∀ e ∈ steps u v xs, load ds e ≤ d e.1 e.2) ∧
    L = total (fun e => d e.1 e.2) (steps u v xs) ∧ C = total (common X) ds ∧
    U = total (separation u v) ds ∧ Ω = slack d ds u v xs ∧ Ωi = inside d ds es

theorem Computed.spec {I : Instance V} {rows : V → List (Atom V)} {X : Region V}
    {L C U Ω Ωi : Rat} (c : Computed I rows X L C U Ω Ωi) :
    L = 2*priceOn I rows X - 2*C - U + Ω ∧ Ωi ≤ Ω := by
  obtain ⟨d,u,v,xs,es,rfl,sub,feasible,rfl,rfl,rfl,rfl,rfl⟩ := c
  rw [← pay_eq]
  exact ⟨comparison _ _ _ _ _,interior_le _ _ sub feasible⟩

def atVertex (x : V) (d : Atom V) := if d.cell x then d.price else 0

theorem endpoints (ds : List (Atom V)) (X : Region V) {u v : V} (x : X u) (y : X v) :
    2*total (common X) ds + total (separation u v) ds ≤
      total (atVertex u) ds + total (atVertex v) ds := by
  induction ds with
  | nil => simp only [total]; grind
  | cons d ds ih =>
    have term : 2*common X d + separation u v d ≤ atVertex u d + atVertex v d := by
      have := d.nonneg
      have hx : Sub X d.cell → d.cell u := fun all => all x
      have hy : Sub X d.cell → d.cell v := fun all => all y
      unfold common separation indicator atVertex
      by_cases h : Sub X d.cell
      · simp only [if_pos h,hx h,hy h,if_true]
        grind
      · rw [if_neg h]
        split <;> split <;> split <;> grind
    simp only [total]
    grind

def EndTimes (I : Instance V) (rows : V → List (Atom V)) (X : Region V) (U T err : Rat) :=
  let ds := I.vertices.flatMap rows
  ∃ u v, X u ∧ X v ∧ U = total (separation u v) ds ∧
    total (atVertex u) ds ≤ T + err ∧ total (atVertex v) ds ≤ T + err

theorem Computed.endpoints_paid {I : Instance V} {rows : V → List (Atom V)} {X : Region V}
    {L C U Ω Ωi T err : Rat} (c : Computed I rows X L C U Ω Ωi)
    (times : EndTimes I rows X U T err) : 2*C + U ≤ 2*T + 2*err := by
  obtain ⟨u,v,x,y,sep,left,right⟩ := times
  obtain ⟨_,_,_,_,_,_,_,_,_,commonEq,_,_,_⟩ := c
  have := endpoints (I.vertices.flatMap rows) X x y
  grind

end
end Orienteering.Prune.Path
