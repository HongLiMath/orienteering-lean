import Orienteering.GapSaving
import Orienteering.TreePrefix

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}


/-- The algorithm knows the graph of admissible edges. Realizability
refers to distances in its metric closure. -/
def Realizable (I : Instance V) (allowed : V × V → Bool) (n : Nat) (e : V × V) :=
  ∃ es, Trail e.1 e.2 es ∧ es.length ≤ n ∧ (∀ a ∈ es, allowed a) ∧
    total (metric I) es ≤ metric I e

def toll (I : Instance V) (allowed : V × V → Bool) (e a : V × V) :=
  if allowed a then metric I a else metric I e + 1

def routeEdge (I : Instance V) (allowed : V × V → Bool) (n : Nat) (e : V × V) :=
  solveTo I (toll I allowed e) e.2 n e.1

def expand (I : Instance V) (allowed : V × V → Bool) (n : Nat) (es : Pairs V) :=
  es.flatMap (routeEdge I allowed n)

variable {allowed : V × V → Bool}

theorem route_ok (h : Realizable I allowed n e) :
    let rs := routeEdge I allowed n e
    (∀ a ∈ rs, allowed a) ∧ total (metric I) rs ≤ metric I e := by
  obtain ⟨es,path,len,ok,cost⟩ := h
  have eq (ds : Pairs V) (legal : ∀ a ∈ ds, allowed a) :
      total (toll I allowed e) ds = total (metric I) ds :=
    congr_total ds (fun a m => if_pos (legal a m))
  let rs := routeEdge I allowed n e
  have le : total (toll I allowed e) rs ≤ metric I e :=
    Rat.le_trans (solve_min I _ path len) (by unfold weighs; rw [eq _ ok]; exact cost)
  have nonneg (a : V × V) : 0 ≤ toll I allowed e a := by
    unfold toll metric
    split
    · exact I.nonneg _ _
    have := I.nonneg e.1 e.2
    grind
  have all (a : V × V) (m : a ∈ rs) : allowed a := by
    apply Classical.byContradiction
    intro no
    have ub := Rat.le_trans (one_le rs (f := toll I allowed e) (fun b _ => nonneg b) m) le
    rw [toll,if_neg no] at ub
    grind
  rw [eq _ all] at le
  exact ⟨all,le⟩

theorem expand_size (I : Instance V) (allowed : V × V → Bool) (n : Nat) (es : Pairs V) :
    (expand I allowed n es).length ≤ es.length*(n+1) := by
  unfold expand
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have le : (routeEdge I allowed n e).length ≤ n+1 := (solve_spec ..).2
    omega

theorem expand_net (I : Instance V) (allowed : V × V → Bool) (n : Nat) (es : Pairs V) (v : V) :
    total (divergence v) es = total (divergence v) (expand I allowed n es) := by
  unfold expand
  induction es with
  | nil => rfl
  | cons e es ih =>
    have path : Trail e.1 e.2 (routeEdge I allowed n e) := (solve_spec ..).1
    rw [List.flatMap_cons,total_append,path.net,total,ih]

theorem expand_valid (h : ∀ e ∈ es, Realizable I allowed n e) :
    (∀ a ∈ expand I allowed n es, allowed a) ∧
    total (metric I) (expand I allowed n es) ≤ total (metric I) es := by
  unfold expand
  induction es with
  | nil => exact ⟨by simp,Rat.le_refl⟩
  | cons e es ih =>
    obtain ⟨m,r⟩ := List.forall_mem_cons.mp h
    obtain ⟨a,b⟩ := route_ok m
    obtain ⟨c,d⟩ := ih r
    rw [List.flatMap_cons,total_append,total]
    exact ⟨List.forall_mem_append.mpr ⟨a,c⟩,by grind⟩


end Gap

end Orienteering.Discount
