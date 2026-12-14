import Orienteering.DiscountFlow
import Orienteering.HybridApply

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


def nonnegative (t : Rat) := if 0 ≤ t then t else 0
theorem nonnegative_pos (t : Rat) : 0 ≤ nonnegative t := by unfold nonnegative; split <;> grind

/-- Record each price increment separately. Simultaneous events
and consecutive appearances of the same mask need no special cases. -/
def piece (s : Growth.State V) (t : Rat) (r : V) : Block V :=
  ⟨fun v => decide (s.rep v = s.rep r),nonnegative (s.increase t r),nonnegative_pos _⟩

def increments (fs : List (Frame V)) :=
  fs.flatMap fun f => f.before.roots.map (piece f.before f.move.1)

def free (qs : List (V × V)) (b : Block V) :=
  qs.all fun e => !b.mask e.1 && !b.mask e.2

def eligible (fs : List (Frame V)) (qs : List (V × V)) :=
  (increments fs).filter (free qs)

def metric (I : Instance V) (e : V × V) := I.d e.1 e.2

theorem source (mb : b ∈ increments fs) (s : Growth.State V) :
    Growth.Block fs s (accepts b.mask) := by
  obtain ⟨a,m,k⟩ := List.mem_flatMap.mp mb
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp k
  refine .inl ⟨a,m,r,?_⟩
  funext v
  simp [accepts,piece,Growth.State.cell]

theorem laminar (h : History I A lam fs s) : Nested (increments fs) := by
  intro a ma b mb
  rcases h.nested (source ma s) (source mb s) with l | r | d
  · exact .inl (fun _ m => l m)
  · exact .inr (.inl (fun _ m => r m))
  exact .inr (.inr (fun _ m k => d m k))

theorem eligible_nested (h : History I A lam fs s) (qs : List (V × V)) :
    Nested (eligible fs qs) :=
  fun _ a _ b => laminar h _ (List.mem_filter.mp a).1 _ (List.mem_filter.mp b).1

omit [DecidableEq V] in
theorem free_iff : free qs b ↔ ∀ e ∈ qs, ¬b.mask e.1 ∧ ¬b.mask e.2 := by
  simp [free,List.all_eq_true]

theorem free_all (fs : List (Frame V)) (qs : List (V × V)) : Avoids (eligible fs qs) qs :=
  fun _ m => free_iff.mp (List.mem_filter.mp m).2

omit [DecidableEq V] in
theorem free_below (sub : Within b c) (ok : free qs c) : free qs b := by
  apply free_iff.mpr
  intro e m
  obtain ⟨p,q⟩ := free_iff.mp ok _ m
  exact ⟨fun h => p (sub _ h),fun h => q (sub _ h)⟩

theorem piece_price (s : Growth.State V) {t : Rat} (pos : 0 ≤ t) (x y r : V) :
    (piece s t r).weight * crosses (piece s t r) (x,y) =
      across x y (s.cell r) * s.increase t r := by
  have h : 0 ≤ s.increase t r := by unfold Growth.State.increase; split <;> grind
  simp only [piece,nonnegative,h,if_true,across,Prune.Path.indicator,crosses,Growth.State.cell]
  split <;> split <;> grind

theorem incremental_price (h : History I A lam fs s) (x y : V) :
    total (fun b => b.weight * crosses b (x,y)) (increments fs) = prices fs (across x y) := by
  induction h with
  | beginRun => rfl
  | @event fs s o prev ok ih =>
    have pos := delay prev.sound ok
    rw [increments,List.flatMap_append,List.flatMap_singleton,total_append,
      prices_next]
    unfold increments at ih
    rw [ih]
    apply congrArg
    change total _ (s.roots.map (piece s o.1)) = _
    unfold period
    generalize s.roots = rs
    induction rs with
    | nil => rfl
    | cons a rs step => rw [List.map_cons,total,total,step,piece_price s pos]

end Orienteering.Discount
