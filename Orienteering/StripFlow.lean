import Orienteering.StripNetwork

/-! Using the whole strip as one window. For the comparison, one can
reverse a single maximum deviation and shortcut the three resulting
pieces. The routed paths may split or coincide. -/
namespace Orienteering.Strip
open DP Transport

variable {V : Type} (I : Instance V) (a : V) (R : Rat)

def straight (x y : V) : WindowFlow V := ⟨x,y,[],[⟨x,y,1⟩]⟩
def turn (x u v y : V) : WindowFlow V :=
  ⟨x,y,[(u,v)],[⟨x,u,1⟩,⟨v,u,1⟩,⟨v,y,1⟩]⟩

theorem straight_ok (x y : V) : Feasible I a R (straight x y) := by
  refine ⟨by simp [straight],by simp [straight,Separated],by simp [straight],?_,?_⟩
  · intro e h
    obtain rfl := List.mem_singleton.mp h
    exact (show (0 : Rat) ≤ 1 by decide)
  · intro z
    simp only [straight,net,demand,total]; grind

theorem turn_ok (x y u v : V) (size : I.d u v = R) (dev : Grid.bad I a (u,v)) :
    Feasible I a R (turn x u v y) := by
  refine ⟨?_,by simp [turn,Separated],?_,?_,?_⟩
  · intro z h
    obtain rfl := List.mem_singleton.mp h
    rw [size]; exact Rat.le_refl
  · intro z h
    obtain rfl := List.mem_singleton.mp h
    exact dev
  · simp [turn,show (0 : Rat) ≤ 1 by decide]
  · intro z
    simp only [turn,net,demand,total]
    grind

structure Plan (I : Instance V) (a : V) (R : Rat) (x y : V) (vs : List V)
    (w : WindowFlow V) (save : Rat) : Prop where
  valid : Feasible I a R w
  endpoints : w.left = x ∧ w.right = y
  span : 2*save ≤ Transport.span I w.pairs
  nonneg : 0 ≤ save
  max : Hit I a R vs → R ≤ 2*save

theorem comparison_flow {x y : V} {vs : List V} (pos : 0 ≤ R)
    (e : Ends x y vs) :
    ∃ w save, Plan I a R x y vs w save ∧ volume I w.flow ≤ along I.d vs := by
  classical
  by_cases hit : Hit I a R vs
  · obtain ⟨⟨u,v⟩,m,dev,eq⟩ := hit
    change I.d u v = R at eq
    have half : 2*(R/2) = R := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
    refine ⟨turn x u v y,R/2,⟨turn_ok I a R x y u v eq dev,⟨rfl,rfl⟩,?_,
      by grind,fun _ => by grind⟩,?_⟩
    · simp only [turn,Transport.span,total]
      grind
    · have := via_pair I e m
      simp only [turn,volume,total,Rat.one_mul]
      rw [I.symm v u]
      grind
  · refine ⟨straight x y,0,⟨straight_ok I a R x y,⟨rfl,rfl⟩,?_,Rat.le_refl,
      fun h => (hit h).elim⟩,?_⟩
    · simp only [straight,Transport.span,total]; grind
    · simp only [straight,volume,total,Rat.one_mul,Rat.add_zero]
      exact direct I e

variable {I a R} {x y : V} {vs : List V} {w : WindowFlow V} {save : Rat}

theorem Plan.routing (p : Plan I a R x y vs w save) {α L h : Rat}
    (cost : h + volume I w.flow ≤ 2*L + α) :
    Routing I (I.d a y - I.d a x) save α 0 h L := by
  refine ⟨a,R,[w],?_,?_,?_,?_⟩
  · intro z m
    obtain rfl := List.mem_singleton.mp m
    exact p.valid
  · rw [projection,total,p.endpoints.1,p.endpoints.2,total,Rat.add_zero]
  · rw [reversed,total,total,Rat.add_zero]; exact p.span
  · rw [distance,total,total]; grind

end Orienteering.Strip
