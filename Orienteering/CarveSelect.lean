import Orienteering.CarvePieces

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


variable [DecidableEq V] {m : Nat}

def Paid (I : Instance V) (es : List (V × V)) (N m D K : Nat) (g r : Rat) :=
  ∃ u v : Nat, D*u ≤ N ∧ v*(K+1) ≤ N ∧
    total (metric I) es ≤ (u:Rat)*(2*g) + ((m*v:Nat):Rat)*(2*r+2*g)

structure Selected (I : Instance V) (g r : Rat) (D K m : Nat)
    (cs : List (List V)) (ts us : List (Trip V)) (es : List (V × V)) : Prop where
  sub : us.Sublist ts
  hit : ∀ u ∈ us, u.src ∈ cs.flatten
  avoids : Skips us (large K cs)
  net : ∀ v, total (divergence v) (us.map edge ++ es) = total (divergence v) (ts.map edge)
  size : us.length + es.length ≤ ts.length
  links : ∀ e ∈ es, Joins ts e
  paid : Paid I es ts.length m D K g r

omit [DecidableEq V] in
theorem list_price {U : Type} (ls : List U) (f : U → Rat) {p : Rat} (h : ∀ a ∈ ls, f a ≤ p) :
    total f ls ≤ (ls.length:Rat)*p := by
  induction ls with
  | nil => change (0:Rat) ≤ 0*p; rw [Rat.zero_mul]; exact Rat.le_refl
  | cons a ls ih =>
    have left := h _ (.head _)
    have right := ih (fun _ m => h _ (.tail _ m))
    rw [total,List.length_cons,Rat.natCast_add,Rat.add_mul]
    grind

theorem Clipped.select (p : Clipped ts m (large K cs) I (2*r+2*g) us es)
    (part : Packed I h r D (ts.map Trip.src) cs) (nn : 0 ≤ g) (pos : 0 ≤ r)
    (short : ∀ t ∈ ts, I.d t.src t.dst ≤ 2*g) :
    Selected I g r D K m cs ts (us.filter (kept cs)) ((dropSteps cs us).map edge ++ es) := by
  have dropped : ∀ t ∈ dropSteps cs us, t ∈ ts :=
    fun _ m => p.sub.subset (List.mem_filter.mp m).1
  refine ⟨List.Sublist.trans List.filter_sublist p.sub,?_,?_,?_,?_,?_,?_⟩
  · intro u m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  · intro t mt
    exact p.avoids t (List.mem_filter.mp mt).1
  · intro v
    have h := p.net v
    rw [total_append] at h
    rw [total_append,total_append,← Rat.add_assoc,sum_steps,h]
  · have len := (List.filter_append_perm (kept cs) us).length_eq
    change (us.filter (kept cs) ++ dropSteps cs us).length = _ at len
    rw [List.length_append] at len
    rw [List.length_append,List.length_map,← Nat.add_assoc,len]
    exact p.size
  · intro e m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp h
      exact ⟨⟨t,dropped t mt,rfl⟩,t,dropped t mt,rfl⟩
    exact (p.links _ h).1
  refine ⟨(dropSteps cs us).length,(large K cs).length,?_,?_,?_⟩
  · rw [drop_length]
    simpa only [List.length_map] using part.loss (p.sub.map Trip.src)
  · simpa only [List.length_map] using part.few K
  have sh := list_price ((dropSteps cs us).map edge) (metric I) (p := 2*g) (by
    intro e m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact short t (dropped _ mt))
  rw [List.length_map] at sh
  have lg := Rat.le_trans (list_price es (metric I) (fun _ m => (p.links _ m).2))
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr p.count) (by grind))
  rw [total_append]
  grind

end Orienteering.Discount.Carve
