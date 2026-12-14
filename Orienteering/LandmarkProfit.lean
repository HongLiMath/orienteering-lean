import Orienteering.LandmarkFees

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]


theorem earned_mono (bs : List (Block V)) (used : ∀ b, touches b H → touches b K) :
    earned bs H ≤ earned bs K := by
  apply Prune.Path.compare_sum
  intro b _
  have := b.pos
  have := used b
  split <;> split <;> grind

theorem profit_perm (I : Instance V) (bs : List (Block V)) (perm : es.Perm ds) :
    profit I bs es = profit I bs ds := by
  have h (b : Block V) : touches b es = true ↔ touches b ds = true := by
    simp only [touches,List.any_eq_true,perm.mem_iff]
  unfold profit earned
  simp only [h,perm_total perm (metric I)]

theorem reverse_profit (I : Instance V) (bs : List (Block V)) (H K : Pairs V) :
    profit I bs (H++K) ≤ profit I bs (H++backwards K) := by
  have win : earned bs (H++K) ≤ earned bs (H++backwards K) := by
    apply earned_mono
    intro b m
    rw [touches_append] at m ⊢
    exact (Bool.or_eq_true ..).mpr (((Bool.or_eq_true ..).mp m).imp_right Reserve.touches_back)
  have len : total (metric I) (backwards K) = total (metric I) K :=
    backwards_sum _ I.symm K
  unfold profit
  rw [total_append,total_append,len]
  grind

theorem closing (I : Instance V) (bs : List (Block V)) (H : Pairs V) (e : V × V) :
    profit I bs H - metric I e ≤ profit I bs (H++[e]) := by
  have win : earned bs H ≤ earned bs (H++[e]) := earned_mono bs (fun b hit => by
    rw [touches_append,hit]; rfl)
  unfold profit
  rw [total_append,total,total]
  grind

theorem back_len (K : Pairs V) : (backwards K).length = K.length := by simp [backwards]

theorem back_legal (v : Z.Legal K) : Z.Legal (backwards K) := by
  intro e m
  obtain ⟨⟨u,w⟩,k,rfl⟩ := List.mem_map.mp m
  have h := v _ (List.mem_reverse.mp k)
  change (Z.allowed w && Z.allowed u) = true
  rw [Bool.and_comm]; exact h

theorem legal_join (l : Z.Legal es) (r : Z.Legal ds) : Z.Legal (es++ds) :=
  fun _ h => (List.mem_append.mp h).elim (l _) (r _)

end Orienteering.Discount.Landmark
