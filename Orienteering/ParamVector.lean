import Orienteering.ParamEndpoint

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {b c : State V} {e d : Rat}


open Classical
noncomputable section

variable {fs : List (Frame V)} {cs : List (Region V)}

def atBlock (D S : Region V) : Rat := if S = D then 1 else 0

def price (fs : List (Frame V)) (D : Region V) := prices fs (atBlock D)

theorem prices_plus (fs : List (Frame V)) (g h : Region V → Rat) :
    prices fs (fun D => g D + h D) = prices fs g + prices fs h := by
  unfold prices
  rw [← Prune.Path.add_sum]
  apply congr_total
  intro f _
  unfold period
  simp only [Rat.add_mul]
  rw [Prune.Path.add_sum]

theorem prices_zero (fs : List (Frame V)) : prices fs (fun _ => 0) = 0 := by
  have eq := prices_plus fs (fun _ => 0) (fun _ => 0)
  simp only [Rat.zero_add] at eq
  grind

theorem price_full (h : History I A lam fs s) : price fs full = 0 := by
  unfold price
  induction h with
  | beginRun => rfl
  | @event fs s o prev ok ih =>
    rw [prices_next,ih,Rat.zero_add]
    refine Eq.trans (congr_total _ ?_) (sum_zero _)
    intro r _
    obtain ⟨z,ne⟩ := other prev.sound ok r
    have diff : s.cell r ≠ full := fun eq =>
      ne (Eq.symm (show s.cell r z from eq.symm ▸ (show full z from trivial)))
    rw [atBlock,if_neg diff,Rat.zero_mul]

theorem sum_prices (fs : List (Frame V)) (h : cs.Nodup) :
    total (price fs) cs = prices fs (fun D => if D ∈ cs then 1 else 0) := by
  induction cs with
  | nil => simp only [List.not_mem_nil,if_false,prices_zero,total]
  | cons D cs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    rw [total,ih nd,price,← prices_plus]
    congr 1
    funext S
    simp only [atBlock,List.mem_cons]
    split <;> split <;> (try split) <;> grind

def absolute (x : Rat) : Rat := if 0 ≤ x then x else -x

def variation (fs gs : List (Frame V)) (cs : List (Region V)) :=
  total (fun D => absolute (price fs D - price gs D)) cs

theorem variation_split (fs gs : List (Frame V)) (cs : List (Region V)) :
    let up := cs.filter fun D => decide (price gs D ≤ price fs D)
    let down := cs.filter fun D => !decide (price gs D ≤ price fs D)
    variation fs gs cs = (total (price fs) up - total (price gs) up) +
      (total (price gs) down - total (price fs) down) := by
  induction cs with
  | nil => simp only [variation,total,List.filter_nil]; grind
  | cons D cs ih =>
    by_cases a : price gs D ≤ price fs D <;>
      simp [variation,total,absolute,a] at ih ⊢ <;> split <;> grind

variable {js : List Job} {l r limit : Rat}

theorem price_subset (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (nd : cs.Nodup) (proper : full ∉ cs) :
    Dist (total (price (run I A l).periods) cs) (total (price (run I A r).periods) cs)
      (2 * error I.vertices.length η) := by
  rw [sum_prices _ nd,sum_prices _ nd]
  exact endpoint_prices here pair fixed mesh cover
    ⟨if_neg proper,by intro D; split <;> grind⟩

/-- The l1 estimate holds for any enumeration without repetition of
proper blocks, so the enumeration can be the union of both supports. -/
theorem l1 (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (nd : cs.Nodup) (proper : full ∉ cs) :
    variation (run I A l).periods (run I A r).periods cs ≤ 4 * error I.vertices.length η := by
  have any (p : Region V → Bool) := price_subset here pair fixed mesh cover
    (nd.sublist (List.filter_sublist (p := p))) (fun h => proper (List.mem_filter.mp h).1)
  have low := (any (fun D => decide (price (run I A r).periods D ≤ price (run I A l).periods D))).1
  have high := (any (fun D => !decide (price (run I A r).periods D ≤ price (run I A l).periods D))).2
  rw [variation_split]
  grind

end

end Orienteering.Growth.Param
