import Orienteering.CarveQuota
import Orienteering.SeriesFlow
import Orienteering.ZoneMargin

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


def area (I : Instance V) (g : Rat) (Z c : List V) : Zone V where
  allowed y := c.any fun x => decide (I.d x y ≤ 4*g)
  vet x := decide (x ∉ Z)
  near x y := decide (I.d x y < 2*g)

def task (I : Instance V) (g : Rat) (Z : List V) (qs : List (V × V))
    (c : List V) : Group V :=
  ⟨area I g Z c,qs.filter (fun e => occurs c e.1)⟩

def jobs (I : Instance V) (g : Rat) (Z : List V) (qs : List (V × V))
    (cs : List (List V)) :=
  (cs.map (task I g Z qs)).filter fun j => !j.qs.isEmpty

theorem job_mem :
    j ∈ jobs I g Z qs cs ↔ (∃ c ∈ cs, task I g Z qs c = j) ∧ j.qs ≠ [] := by
  simp [jobs]

theorem area_mem :
    (area I g Z c).allowed x ↔ ∃ z ∈ c, I.d z x ≤ 4*g := by
  simp [area]

theorem disjoint (sep : cs.Pairwise (Far I (10*g))) (nn : 0 ≤ g)
    (Z : List V) (qs : List (V × V)) :
    Batch.Disjoint (jobs I g Z qs cs) := by
  unfold jobs Batch.Disjoint
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  apply sep.imp
  intro b d apart v l u
  obtain ⟨x,mx,hx⟩ := area_mem.mp l
  obtain ⟨y,my,hy⟩ := area_mem.mp u
  have := apart x mx y my
  have tri := I.triangle x v y
  rw [I.symm v y] at tri
  grind

theorem diameter (narrow : Narrow I r c) (limit : 4*r+16*g ≤ κ)
    (l : (area I g Z c).allowed x) (u : (area I g Z c).allowed y) :
    2*I.d x y ≤ κ := by
  obtain ⟨a,ma,ha⟩ := area_mem.mp l
  obtain ⟨b,mb,hb⟩ := area_mem.mp u
  have := narrow a ma b mb
  have tri := I.triangle x a y
  rw [I.symm x a] at tri
  have := I.triangle a b y
  grind

theorem task_qs (I : Instance V) (g : Rat) (Z c : List V) (us : List (Trip V)) :
    (task I g Z (us.map edge) c).qs = (bucket c us).map edge := by
  simp only [task,List.filter_map]
  rfl

/-- Comparison paths are reconstructed only in the proof. Their
internal vertices are never arguments to jobs. -/
def pathsFor (us : List (Trip V)) (j : Group V) :=
  (us.filter fun t => decide (t.src ∈ j.qs.map Prod.fst)).flatMap Trip.arcs

theorem paths_task (I : Instance V) (g : Rat) (Z c : List V) (us : List (Trip V)) :
    pathsFor us (task I g Z (us.map edge) c) = (bucket c us).flatMap Trip.arcs := by
  rw [pathsFor,task_qs]
  apply congrArg (List.flatMap Trip.arcs)
  apply List.filter_congr
  intro t mt
  by_cases inside : t.src ∈ c
  · have h : t.src ∈ ((bucket c us).map edge).map Prod.fst :=
      List.mem_map.mpr ⟨edge t,List.mem_map.mpr ⟨t,bucket_mem.mpr ⟨mt,inside⟩,rfl⟩,rfl⟩
    simp only [occurs,decide_eq_true h,decide_eq_true inside]
  have h : t.src ∉ ((bucket c us).map edge).map Prod.fst := by
    intro m
    obtain ⟨e,me,eq⟩ := List.mem_map.mp m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp me
    change u.src = t.src at eq
    exact inside (eq ▸ (bucket_mem.mp mu).2)
  simp only [occurs,decide_eq_false h,decide_eq_false inside]

end Orienteering.Discount.Carve
