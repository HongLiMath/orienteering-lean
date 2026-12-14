import Orienteering.CarveFlowDrop

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

open DP Growth Prune.Path
variable {es ds qs : List (V × V)}

theorem extend_pieces (p : Pieces x y qs es) (t : Trail y z ds) :
    Pieces x z qs (es ++ ds) := by
  cases p with
  | base r => exact .base (r.append t)
  | step p m r =>
    rw [List.append_assoc]
    exact .step p m (r.append t)

theorem next_piece (I : Instance V) (a z : V) (p : Pieces x y qs es) :
    ∃ rs, Pieces x z rs (es ++ [(y,z)]) ∧ rs.length ≤ qs.length+1 ∧
      Transport.reverseGain I a rs =
        Transport.reverseGain I a qs + descent (I.d a y) (I.d a z) := by
  have t : Trail y z [(y,z)] := .cons (.nil _)
  unfold descent
  split
  · exact ⟨qs,extend_pieces p t,Nat.le_succ _,(Rat.add_zero _).symm⟩
  refine ⟨(y,z)::qs,?_,Nat.le_refl _,?_⟩
  · have r := Pieces.step p t (.nil z)
    rw [List.append_nil] at r
    exact r
  unfold Transport.reverseGain
  rw [total]
  exact Rat.add_comm _ _

theorem continue_down (I : Instance V) (a : V) (p : Pieces x y qs es) (t : Trail y z ds) :
    ∃ rs, Pieces x z rs (es ++ ds) ∧ rs.length ≤ qs.length+ds.length ∧
      Transport.reverseGain I a rs = Transport.reverseGain I a qs + retreat I a (chain y ds) := by
  induction t generalizing qs es with
  | nil =>
    rw [List.append_nil]
    exact ⟨qs,p,Nat.le_refl _,(Rat.add_zero _).symm⟩
  | @cons u v w ds t ih =>
    obtain ⟨ms,k,n,e⟩ := next_piece I a u p
    obtain ⟨rs,h,size,eq⟩ := ih k
    rw [List.append_assoc,List.singleton_append] at h
    refine ⟨rs,h,by rw [List.length_cons]; omega,?_⟩
    rw [eq,e,Rat.add_assoc]
    rfl

theorem downs (I : Instance V) (a x y : V) (xs : List V) :
    ∃ rs, Pieces x y rs (steps x y xs) ∧ rs.length ≤ (steps x y xs).length ∧
      Transport.reverseGain I a rs = retreat I a (route x y xs) := by
  obtain ⟨rs,h,n,e⟩ := continue_down I a (.base (.nil x)) (trail_steps x y xs)
  rw [chain_steps,show Transport.reverseGain I a [] = 0 from rfl,Rat.zero_add] at e
  exact ⟨rs,h,by simpa using n,e⟩

end Orienteering.Discount.Carve.Scales
