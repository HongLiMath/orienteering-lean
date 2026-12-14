import Orienteering.CarveMaximum

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Prune.Path Refine

omit [DecidableEq V] in
theorem steps_size (a b : V) (ls : List V) : (steps a b ls).length = ls.length+1 := by
  induction ls generalizing a with
  | nil => rfl
  | cons u vs ih => rw [steps,List.length_cons,ih,List.length_cons]

omit [DecidableEq V] in
theorem step_count (n : Nat) (x y : V) (xs : List V) :
    (steps (.inl x) (.inl y) (via n x y xs)).length = (xs.length+1)*(n+1) := by
  rw [← sub_steps]
  induction xs generalizing x with
  | nil =>
    simp [subdivided,steps,steps_size,trail]
  | cons u us ih =>
    rw [steps,subdivided,List.flatMap_cons,List.length_append,steps_size]
    change _ + (subdivided n (steps u y us)).length = _
    rw [ih,List.length_cons,Nat.succ_mul (us.length+1)]
    simp only [trail,List.length_map,List.length_range,Nat.add_comm]

def hops (I : Instance V) (n : Nat) := I.vertices.length*(n+1)

theorem fits_hops (I : Instance V) (n : Nat) (simple : (route x y xs).Nodup) :
    (steps (.inl x) (.inl y) (via n x y xs)).length ≤ hops I n := by
  have le := nodup_bound _ _ simple (fun {v} _ => I.complete v)
  simp only [route,List.length_cons,List.length_append,List.length_nil] at le
  rw [step_count,hops]
  exact Nat.mul_le_mul_right _ (by omega)

omit [DecidableEq V] in
theorem routes_more (ok : Routes n qs es) (le : n ≤ m) : Routes m qs es := by
  induction ok with
  | nil => exact .nil
  | cons p l _ ih => exact .cons p (Nat.le_trans l le) ih

variable {M : Nat} {w : Plan V}

theorem Valid.more (ok : Valid I g α κ D L n M x y qs es w) (le : n ≤ m) :
    Valid I g α κ D L m M x y qs es w := by
  refine ⟨ok.pins,ok.few,?_⟩
  intro Z A hz fix
  obtain ⟨walks,s⟩ := ok.serve Z A hz fix
  exact ⟨walks,s.localJobs,s.apart,s.skip,fun j mj =>
    ⟨routes_more (s.applies j mj).1 le,(s.applies j mj).2⟩,s.margin,s.inside,s.net,s.ends,
    s.near,s.size,s.direct⟩

end Orienteering.Discount.Carve
