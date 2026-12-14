import Orienteering.ZoneBound

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Zone
variable {z : Zone V} {p : Nat} {D M : Rat} {ts : List (Trip V)}


def route (I : Instance V) (A : V → Bool) (lam D : Rat) (z : Zone V)
    (qs : List (V × V)) (n p : Nat) :=
  let bs := pool I z (run I A lam).periods qs
  let M := limit qs.length n p D bs
  pairPaths (flow I (completeTree I A lam) (charged I z M) bs qs n p) qs

theorem nested (h : History I A lam fs s) (qs : List (V × V)) (z : Zone V) :
    Nested (pool I z fs qs) :=
  fun _ m _ k => eligible_nested h qs _ (List.mem_filter.mp m).1 _ (List.mem_filter.mp k).1

theorem avoid (I : Instance V) (z : Zone V) (fs : List (Frame V)) (qs : List (V × V)) :
    Avoids (pool I z fs qs) qs :=
  fun b m => free_all fs qs b (List.mem_filter.mp m).1

theorem route_spec (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (r : Routes n qs ds) (ok : z.Legal ds) :
    let N := I.vertices.length
    let bs := pool I z (run I A lam).periods qs
    let ts := route I A lam D z qs n p
    Paired qs ts ∧ z.Legal (arcs ts) ∧
      total (metric I) (arcs ts) - rebate bs ts ≤
        objective (metric I) bs 1 ds + total Block.weight bs/(p : Rat) ∧
      (arcs ts).length ≤ iterations qs n p * (qs.length * (n+1)) + 3*N*N*N := by
  let fs := (run I A lam).periods
  let bs := pool I z fs qs
  let M := limit qs.length n p D bs
  have h := (record I A pos).1
  have av := avoid I z fs qs
  have rp : ∀ e, 0 ≤ residual (metric I) bs e := positive h z qs
  have mp : 0 ≤ M := limit_pos _ _ _ (Rat.le_trans (I.nonneg x x) (bound x)) pp
  have np : ∀ e, 0 ≤ residual (charged I z M) bs e := by
    intro e
    rw [difference]
    have := rp e
    split <;> grind
  obtain ⟨bal,price,size⟩ := flow_spec I (price_support I fixed pos z qs M)
    (nested h qs z) av np pp r
  obtain ⟨pair,used,left,sub,part⟩ := pair_spec bal
  have raw := Rat.le_trans (path_objective sub part np) price
  obtain ⟨legal,le⟩ := remove_fee bound pp rp r ok raw
  rw [pair.price av] at le
  have count : bs.length ≤ 3*I.vertices.length*I.vertices.length :=
    Nat.le_trans (List.length_filter_le ..) (eligible_bounds h fixed bound qs).1
  have eq := part.length_eq
  rw [List.length_append] at eq
  refine ⟨pair,legal,le,Nat.le_trans sub.length_le ?_⟩
  have less := Nat.mul_le_mul_right I.vertices.length count
  dsimp only [bs,fs] at less
  omega


end Zone

end Orienteering.Discount
