import Orienteering.BandGenerateFlags

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

variable [DecidableEq V]

def annotate (I : Instance V) (x y u v : V) (zone : (V → Bool) → Zone V)
    (rows : List (Pairs V)) :=
  walk (fun ds =>
    let p := inspect I x y u v zone ds
    (⟨(ds,p.out),p.work+2⟩ : Result _)) rows

theorem annotate_eq (I : Instance V) (x y u v : V) (zone : (V → Bool) → Zone V)
    (rows : List (Pairs V)) :
    (annotate I x y u v zone rows).out = rows.map (fun ds =>
      let A := mark x y u v ds
      (ds,I.vertices.map A,ds.all (zone A).inside)) := by
  simp only [annotate,walk_out,inspect_eq]

def checkCost (k n : Nat) := listBound (n*n) k * (rowCost k n+2+2)+1

theorem annotate_bound (I : Instance V) (x y u v : V) (zone : (V → Bool) → Zone V) (k : Nat) :
    (annotate I x y u v zone (demands I u v k)).work ≤ checkCost k I.vertices.length := by
  refine Nat.le_trans (walk_work _ _ (m:=rowCost k I.vertices.length+2) ?_)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (demand_count I u v k)) (Nat.le_refl _))
  intro ds h
  exact Nat.add_le_add (inspect_work I x y u v zone h) (Nat.le_refl _)

def checkInner (I : Instance V) (a x y : V) (t : Rat) (item : (V × V) × List (Pairs V)) :=
  let e := item.1
  let p := annotate I x y e.1 e.2 (channel I (I.d a) e.1 e.2 t) item.2
  (⟨(e,p.out),p.work+4⟩ : Result _)

/-- The input tables include the rejected rows. Even the interior
tables when the radius is zero are charged to this version. -/
def inputs (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  let p := prepare I x y k
  let t := beta R
  let q := annotate I x y x y (Whole.zoneOf (Whole.disk I x t)) p.out.full
  let r := walk (checkInner I a x y t) p.out.inner
  (⟨(q.out,r.out),p.work+q.work+r.work+9⟩ : Result _)

def inputCost (k n : Nat) :=
  limit k n + checkCost k n + (n*n*(checkCost k n+4+2)+1) + 9

theorem inputs_bound (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    (inputs I a R x y k).work ≤ inputCost k I.vertices.length := by
  let t := beta R
  let pairs := pairsOf I.vertices I.vertices
  let items := pairs.map (fun e => (e,demands I e.1 e.2 k))
  have len : items.length = I.vertices.length*I.vertices.length := by
    simp only [items,pairs,List.length_map,pairs_size]
  have inner : (walk (checkInner I a x y t) items).work ≤
      I.vertices.length*I.vertices.length*(checkCost k I.vertices.length+4+2)+1 := by
    rw [← len]
    apply walk_work
    intro b mb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mb
    exact Nat.add_le_add (annotate_bound I x y e.1 e.2 _ k) (Nat.le_refl _)
  simp only [inputs,prepare_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (prepare_work I x y k)
    (annotate_bound I x y x y _ k)) inner) (Nat.le_refl _)

theorem input_poly (k : Nat) : Poly (inputCost k) := by
  have p : Poly (checkCost k) := ((list_poly (input.times input) k).times
    (((row_poly k).plus (constant 2)).plus (constant 2))).plus (constant 1)
  have q := ((input.times input).times ((p.plus (constant 4)).plus (constant 2))).plus (constant 1)
  exact (((limit_poly k).plus p).plus q).plus (constant 9)

end Generate

end Orienteering.Discount.Carve.Band.Boundary
