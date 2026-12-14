import Orienteering.PathPayment

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


variable {ts : List (Trip V)}
omit [DecidableEq V]

theorem Paired.ends (h : Paired qs ts) (avoid : Avoids bs qs) (mb : b ∈ bs)
    {p : Trip V} (mp : p ∈ ts) : ¬ b.mask p.src ∧ ¬ b.mask p.dst := by
  have l : p.src ∈ qs.map Prod.fst := h.froms ▸ List.mem_map.mpr ⟨p,mp,rfl⟩
  have r : p.dst ∈ qs.map Prod.snd := h.tos.subset (List.mem_map.mpr ⟨p,mp,rfl⟩)
  obtain ⟨e,m,eq⟩ := List.mem_map.mp l
  obtain ⟨a,k,same⟩ := List.mem_map.mp r
  rw [← eq,← same]
  exact ⟨(avoid _ mb _ m).1,(avoid _ mb _ k).2⟩

theorem Paired.two (h : Paired qs ts) (avoid : Avoids bs qs) (mb : b ∈ bs)
    (visit : touches b (arcs ts)) : 2 ≤ load b (arcs ts) := by
  obtain ⟨e,m,yes⟩ := List.any_eq_true.mp visit
  obtain ⟨p,mp,me⟩ := List.mem_flatMap.mp m
  have k := ((h.paths _ mp).1.load_lower b).2 (List.any_eq_true.mpr ⟨e,me,yes⟩)
  obtain ⟨l,r⟩ := h.ends avoid mb mp
  simp only [bit,if_neg l,if_neg r,Rat.zero_add,Rat.add_zero] at k
  have pos (t : Trip V) : 0 ≤ load b t.arcs :=
    total_nonneg _ (fun e _ => by unfold crosses; split <;> grind)
  unfold load arcs
  rw [total_flat]
  exact Rat.le_trans k (one_le ts (fun t _ => pos t) mp)

/-- One discount per visited block, regardless of how many paths visit it. -/
def rebate (bs : List (Block V)) (ts : List (Trip V)) :=
  total (fun b => if touches b (arcs ts) then 2*b.weight else 0) bs

theorem Paired.price (h : Paired qs ts) (avoid : Avoids bs qs) (d : V × V → Rat) :
    objective d bs 1 (arcs ts) = total d (arcs ts) - rebate bs ts := by
  unfold objective rebate
  apply congrArg
  apply congr_total
  intro b m
  by_cases visit : touches b (arcs ts)
  · have le := h.two avoid m visit
    rw [if_pos visit,Rat.mul_one]
    split
    · next eq => rw [Rat.le_antisymm eq le]; grind
    grind
  rw [if_neg visit,miss_load visit]
  split <;> grind

theorem Paired.size (h : Paired qs ts) : ts.length = qs.length := by
  simpa using congrArg List.length h.froms

theorem Paired.single (h : Paired [(x,y)] ts) :
    ∃ p, ts = [p] ∧ p.src = x ∧ p.dst = y ∧ Trail x y p.arcs ∧ simple x p.arcs := by
  obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp h.size
  have l : p.src = x := by simpa using h.froms
  have r : p.dst = y := by simpa using h.tos
  refine ⟨p,rfl,l,r,?_⟩
  rw [← l,← r]
  exact h.paths _ List.mem_cons_self

end Orienteering.Discount
