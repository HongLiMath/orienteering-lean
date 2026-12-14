import Orienteering.RecoveryNext

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

omit [DecidableEq V] in
/-- The fallback of cache is never used on the surviving keys. -/
theorem table_hit (w : E → Rat) {e : E} (m : e ∈ es) :
    ((es.map (fun a => (a,w a))).find? (fun p => decide (p.1 = e))) = some (e,w e) := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    rw [List.map_cons,List.find?_cons]
    by_cases h : a = e
    · subst a; simp
    simp [h,ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))]

def Stored (n : Nat) (z : Discount.State V E) :=
  (∃ v, z.w = fun _ => v) ∨
  ∃ table : List E, table.length ≤ n ∧ z.es ⊆ table ∧ ∃ u, z.w = cache table u

structure Size (n left : Nat) (z : Discount.State V E) : Prop where
  keys : z.es.length ≤ n
  blocks : z.bs.length ≤ n
  remaining : z.top.length + left ≤ n
  stored : Stored n z

omit [DecidableEq V] in
theorem Size.readable (s : Size n k z) {e : E} (m : e ∈ z.es) :
    (∃ v, z.w = fun _ => v) ∨
      ∃ table : List E, table.length ≤ n ∧ ∃ u : E → Rat, z.w = cache table u ∧
        ((table.map (fun a => (a,u a))).find? (fun p => decide (p.1 = e))) = some (e,u e) := by
  rcases s.stored with a|⟨tb,len,sub,u,eq⟩
  · exact .inl a
  exact .inr ⟨tb,len,u,eq,table_hit u (sub m)⟩

theorem Size.step (s : Size n (k+1) z) {z' : Discount.State V E}
    (hit : Discount.State.next I ends f z = some z') : Size n k z' := by
  have le := s.remaining
  unfold Discount.State.next at hit
  split at hit
  · rename_i b _
    cases hit
    refine ⟨Nat.le_trans (List.length_filter_le ..) s.keys,
      Nat.le_trans (List.length_filter_le ..) s.blocks,?_,?_⟩
    · have h := List.length_filter_le (keep I b) z.top
      simp only [Discount.State.shrink,outer,List.length_cons]
      omega
    rcases s.stored with a|⟨tb,len,sub,u,eq⟩
    · exact .inl a
    exact .inr ⟨tb,len,fun _ m => sub (List.mem_filter.mp m).1,u,eq⟩
  cases hd : direction (wiring I z.top ends) z.es z.w with
  | none => simp [hd] at hit
  | some d =>
    simp [hd] at hit
    subst z'
    exact ⟨s.keys,s.blocks,by simp only [Discount.State.move]; omega,
      .inr ⟨z.es,s.keys,fun _ m => m,_,rfl⟩⟩

end Orienteering.Discount.Recovery.Rounding
