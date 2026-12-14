import Orienteering.CarveJobs

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


def distributed (cs : List (List V)) (us : List (Trip V)) :=
  cs.flatMap (fun c => bucket c us)

theorem Selected.order (s : Selected I g r D K m cs ts us es)
    (p : Packed I h r D (ts.map Trip.src) cs) (nn : 0 ≤ h) : (distributed cs us).Perm us := by
  have eq : us.filter (kept cs) = us :=
    List.filter_eq_self.mpr fun t mt => decide_eq_true (s.hit t mt)
  have hh := by_cell p.sep nn us
  rwa [eq] at hh

theorem distribution (I : Instance V) (g : Rat) (Z : List V) (cs : List (List V))
    (us : List (Trip V)) :
    let js := jobs I g Z (us.map edge) cs
    js.flatMap Group.qs = (distributed cs us).map edge ∧
    js.flatMap (pathsFor us) = (distributed cs us).flatMap Trip.arcs := by
  unfold jobs distributed
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨l,r⟩ := ih
    simp only [List.map_cons,List.filter_cons,List.flatMap_cons,List.map_append,
      List.flatMap_append,task_qs]
    split
    · simp only [List.flatMap_cons,task_qs,paths_task,l,r,and_self]
    rename_i no
    have empty : bucket c us = [] := by simpa using no
    simp only [empty,List.map_nil,List.flatMap_nil,List.nil_append]
    exact ⟨l,r⟩

variable (s : Selected I g r D K m cs ts us es)
    (p : Packed I (10*g) r D (ts.map Trip.src) cs) (nn : 0 ≤ g)

include s p nn in
theorem Selected.requests (Z : List V) :
    ((jobs I g Z (us.map edge) cs).flatMap Group.qs).Perm (us.map edge) := by
  rw [(distribution I g Z cs us).1]
  exact (s.order p (by grind)).map _

omit [DecidableEq V] in
theorem less {U : Type} {ls rs : List U} (h : ls.Sublist rs) (f : U → Rat) (nn : ∀ a, 0 ≤ f a) :
    total f ls ≤ total f rs := by
  induction h with
  | slnil => exact Rat.le_refl
  | cons a _ ih => rw [total]; have := nn a; grind
  | cons₂ a _ ih => rw [total,total]; grind

include s p nn in
theorem Selected.contained (Z : List V) :
    Batch.Contained ((jobs I g Z (us.map edge) cs).flatMap (pathsFor us))
      (ts.flatMap Trip.arcs) := by
  rw [(distribution I g Z cs us).2]
  intro f nonneg _
  rw [total_flat,total_flat,perm_total (s.order p (by grind))]
  exact less s.sub _ (fun t => total_nonneg t.arcs (fun e _ => nonneg e))

include s p nn in
theorem Selected.balance (Z : List V) (v : V) :
    total (divergence v) ((jobs I g Z (us.map edge) cs).flatMap Group.qs ++ es) =
      total (divergence v) (ts.map edge) := by
  rw [total_append,perm_total (s.requests p nn Z),← total_append]
  exact s.net v

end Orienteering.Discount.Carve
