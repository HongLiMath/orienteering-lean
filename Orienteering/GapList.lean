import Orienteering.GapPatch

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}


/-- Replace a disjoint part of the second copy for each gap. -/
def repair (I : Instance V) (es : Pairs V) : List (Slot V) → Pairs V
  | [] => es
  | g :: gs => patch I g es ++ repair I (restOf g es) gs

def ends (gs : List (Slot V)) := gs.map fun g => (g.l,g.r)

def Shift (es ds : Pairs V) (gs : List (Slot V)) :=
  ∀ v, ∃ k, Whole k ∧ total (divergence v) ds =
    total (divergence v) es + total (divergence v) (ends gs) + 2*k

theorem repair_size (I : Instance V) (es : Pairs V) (gs : List (Slot V)) :
    (repair I es gs).length ≤ es.length + 2*gs.length := by
  induction gs generalizing es with
  | nil => simp [repair]
  | cons g gs ih =>
    rw [repair,List.length_append,List.length_cons]
    have perm : (part g es ++ restOf g es).Perm es := List.filter_append_perm _ _
    have size := perm.length_eq
    rw [List.length_append] at size
    have := patch_size I g es
    specialize ih (restOf g es)
    omega

theorem repair_spec (available : ∀ g ∈ gs, Ready I g es (save g)) (sep : gs.Pairwise (Apart es)) :
    Shift es (repair I es gs) gs ∧
    total (metric I) (repair I es gs) + total save gs ≤ total (metric I) es := by
  induction gs generalizing es with
  | nil =>
    refine ⟨fun v => ⟨0,.zero,?_⟩,?_⟩
    · simp only [repair,ends,List.map_nil,total]; grind
    simp only [repair,total]; grind
  | cons g gs ih =>
    obtain ⟨a,tail⟩ := List.forall_mem_cons.mp available
    obtain ⟨diff,rest⟩ := List.pairwise_cons.mp sep
    have sub : (restOf g es) ⊆ es := fun _ m => (List.mem_filter.mp m).1
    obtain ⟨par,le⟩ := ih (es := restOf g es) (fun k m => (tail k m).later (diff k m))
      (rest.imp (fun h e me => h e (sub me)))
    obtain ⟨patchParity,patchBound⟩ := patch_spec a
    have perm : (part g es ++ restOf g es).Perm es := List.filter_append_perm _ _
    rw [repair]
    constructor
    · intro v
      obtain ⟨i,wi,pi⟩ := patchParity v
      obtain ⟨j,wj,pj⟩ := par v
      refine ⟨i+j,wi.add wj,?_⟩
      change _ = _ + total _ ((g.l,g.r)::ends gs) + _
      rw [← perm_total perm _,total_append,total_append,total,pi,pj]
      grind
    rw [← perm_total perm _,total_append,total_append,total]
    grind

theorem repair_parity (h : Shift es ds gs) (par : Parity x y (qs ++ ends gs))
    (eq : ∀ v, total (divergence v) H = total (divergence v) es) :
    Parity x y (qs ++ H ++ ds) := by
  intro v
  obtain ⟨a,wa,pa⟩ := h v
  obtain ⟨b,wb,pb⟩ := par v
  have wh : Whole (total (divergence v) H) := Whole.total (fun e _ => integral_incidence _ _)
  refine ⟨a+b+_,(wa.add wb).add wh,?_⟩
  rw [total_append] at pb
  rw [total_append,total_append,pa,← eq]
  grind


end Gap

end Orienteering.Discount
