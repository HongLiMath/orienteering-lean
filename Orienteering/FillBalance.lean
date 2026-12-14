import Orienteering.PortVisits

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Prune Growth.Param Growth.Param.Wood
variable {f : Wood V} {D : Region V} {b : Block V} {all top : List (Block V)}

variable {c r : Block V} {io : Bool} {xs : List V} {A : V × V → Rat}


omit [DecidableEq V]

def clearBlock (b : Block V) (m : V → Bool) (v : V) := !b.mask v && m v

theorem flux_ones (es : List (V × V)) (m : V → Bool) :
    flux id es ones m = demand es m := by
  simp only [flux,id,ones,demand,Rat.one_mul]

theorem clear_demand (avoid : Avoids all qs) (mb : b ∈ all) (m : V → Bool) :
    demand qs (clearBlock b m) = demand qs m := by
  apply congr_total
  intro e k
  obtain ⟨l,r⟩ := avoid _ mb _ k
  simp [clearBlock,Bool.eq_false_iff.mpr l,Bool.eq_false_iff.mpr r]

theorem demand_split (b : Block V) (es : List (V × V)) (m : V → Bool) :
    demand es m = demand es (clearBlock b m) +
      total (fun v => bit (m v)) (visits b true es) -
      total (fun v => bit (m v)) (visits b false es) := by
  rw [visits_total,visits_total]
  unfold demand
  rw [← Prune.Path.add_sum,← Prune.sum_sub]
  apply congr_total
  intro e _
  cases u : b.mask e.1 <;> cases v : b.mask e.2 <;>
    simp [endOf,u,v,clearBlock,bit] <;> grind

theorem Flat.beside (flat : Flat (b :: top)) (nb : b ∉ top) (m : c ∈ top) :
    Separate b c := fun x l r =>
  nb ((flat _ List.mem_cons_self c (List.mem_cons_of_mem _ m) x l r).symm ▸ m)

theorem clear_constant {m : V → Bool} (ok : ConstantOn top m)
    (flat : Flat (b :: top)) (nb : b ∉ top) : ConstantOn (b :: top) (clearBlock b m) := by
  intro c k x y mx my
  rcases List.mem_cons.mp k with rfl | k
  · simp [clearBlock,mx,my]
  have sep := (flat.beside nb k).flip
  simp [clearBlock,Bool.eq_false_iff.mpr (sep _ mx),Bool.eq_false_iff.mpr (sep _ my),ok c k x y mx my]

theorem restore_balance (bal : Balance id es (b :: top) qs ones)
    (out : Outside id es (b :: top)) (flat : Flat (b :: top)) (nb : b ∉ top)
    (avoid : Avoids all qs) (mb : b ∈ all)
    (inp : visits b false es = [x]) (outp : visits b true es = [y])
    (path : Trail x y ds) (inside : ∀ e ∈ ds, b.mask e.1 ∧ b.mask e.2) :
    Balance id (es ++ ds) top qs ones ∧ Outside id (es ++ ds) top := by
  have off (c : Block V) (mc : c ∈ top) (e : V × V) (me : e ∈ ds) :
      ¬c.mask e.1 ∧ ¬c.mask e.2 :=
    ⟨flat.beside nb mc _ (inside e me).1,flat.beside nb mc _ (inside e me).2⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro m ok
    have price := bal.matchDemand _ (clear_constant ok flat nb)
    rw [flux_ones,clear_demand avoid mb] at price
    rw [flux_ones,show demand (es ++ ds) m = demand es m + demand ds m from total_append _ _ _,
      demand_split b es m,price,inp,outp,path.flux]
    simp only [total]; grind
  · intro c mc io
    have eq : flowAt id ds ones c io = 0 := by
      rw [← Prune.sum_zero ds]
      apply congr_total
      intro e me
      obtain ⟨l,r⟩ := off c mc _ me
      cases io <;> simp [bit,l,r,Rat.mul_zero]
    change total _ (es ++ ds) = _
    rw [total_append]
    change flowAt id es ones c io + flowAt id ds ones c io = 1
    rw [bal.unit c (List.mem_cons_of_mem _ mc),eq,Rat.add_zero]
  intro c mc e me
  rcases List.mem_append.mp me with l | r
  · exact out c (List.mem_cons_of_mem _ mc) e l
  simp [external,Bool.eq_false_iff.mpr (off c mc e r).1]

end Orienteering.Discount
