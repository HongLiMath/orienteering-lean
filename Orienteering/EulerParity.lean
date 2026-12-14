import Orienteering.ReverseRequest
import Orienteering.PortNet
import Orienteering.Units

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Euler
variable {a b u v : V} {e : V × V} {xs ys : List V}


/-- Reversing an arc changes the divergence at its ends by two.
Thus a flow with these balances has exactly the required odd vertices. -/
def Parity (x y : V) (es : List (V × V)) :=
  ∀ v, ∃ k, Whole k ∧ total (divergence v) es = divergence v (x,y) + 2*k

theorem base (x y : V) (qs : List (V × V)) :
    Parity x y (requests x y qs) := by
  induction qs generalizing y with
  | nil =>
    intro v
    exact ⟨0,.zero,by simp [requests,total,Rat.mul_zero]⟩
  | cons e qs ih =>
    obtain ⟨u,z⟩ := e
    intro v
    obtain ⟨k,w,eq⟩ := ih u v
    refine ⟨k + divergence v (z,u),w.add (integral_incidence _ _),?_⟩
    rw [requests,total,total,eq]
    simp only [divergence]
    grind

theorem transfer (h : Parity x y qs)
    (eq : ∀ v, total (divergence v) es = total (divergence v) qs) :
    Parity x y es := by
  intro v
  obtain ⟨k,w,a⟩ := h v
  exact ⟨k,w,(eq v).trans a⟩

theorem double (h : Parity x y es) (ds : List (V × V)) :
    Parity x y (es ++ ds ++ ds) := by
  intro v
  obtain ⟨k,w,a⟩ := h v
  have d : Whole (total (divergence v) ds) := Whole.total (fun e _ => integral_incidence _ _)
  exact ⟨k+_,w.add d,by rw [total_append,total_append,a]; grind⟩

theorem concat (h : Parity x y es) (p : Parity y z ds) : Parity x z (es ++ ds) := by
  intro v
  obtain ⟨k,w,a⟩ := h v
  obtain ⟨l,u,b⟩ := p v
  refine ⟨k+l,w.add u,?_⟩
  rw [total_append,a,b]
  simp only [divergence]
  grind

theorem neutral (h : Parity x x es) (z : V) : Parity z z es := by
  intro v
  obtain ⟨k,w,a⟩ := h v
  exact ⟨k,w,by simp only [divergence] at *; grind⟩

theorem consume (h : Parity x y es) (m : e ∈ es) (side : e = (x,z) ∨ e = (z,x)) :
    Parity z y (es.erase e) := by
  intro v
  obtain ⟨k,w,a⟩ := h v
  rw [perm_total (List.perm_cons_erase m) _,total] at a
  rcases side with rfl | rfl
  · exact ⟨k,w,by simp only [divergence] at *; grind⟩
  exact ⟨k+divergence v (x,z),w.add (integral_incidence ..),
    by simp only [divergence] at *; grind⟩

def incident (x : V) (e : V × V) := decide (x = e.1 ∨ x = e.2)

theorem exhausted (h : Parity x y es) (none : ∀ e ∈ es, ¬incident x e) : x = y := by
  have zero : total (divergence x) es = 0 := by
    refine Eq.trans (congr_total es ?_) (Prune.sum_zero _)
    intro e me
    obtain ⟨l,r⟩ : e.1 ≠ x ∧ e.2 ≠ x := by
      have n := none e me
      simp only [incident,decide_eq_true_eq] at n
      grind
    simp only [divergence,l,r,if_false]; grind
  obtain ⟨k,w,a⟩ := h x
  apply Classical.byContradiction
  intro ne
  rw [zero] at a
  simp [divergence,Ne.symm ne] at a
  have d : Whole (0-k) := Whole.zero.sub w
  have := d.unit (by grind) (by grind)
  grind


end Euler

end Orienteering.Discount
