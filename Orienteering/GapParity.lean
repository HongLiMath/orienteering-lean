import Orienteering.GapSeed

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}


/-- A change of the second copy flips parity only at x and y. -/
def Toggle (x y : V) (es ds : Pairs V) :=
  ∀ v, ∃ k, Whole k ∧ total (divergence v) ds =
      total (divergence v) es + divergence v (x,y) + 2*k

theorem unchanged (x : V) (es : Pairs V) : Toggle x x es es := by
  intro v
  exact ⟨0,.zero,by simp only [divergence]; grind⟩

theorem Toggle.trans (p : Toggle x y es ds) (q : Toggle y z ds qs) :
    Toggle x z es qs := by
  intro v
  obtain ⟨i,wi,a⟩ := p v
  obtain ⟨j,wj,b⟩ := q v
  exact ⟨i+j,wi.add wj,by rw [b,a]; simp only [divergence]; grind⟩

theorem Toggle.append (p : Toggle x y es ds) (qs : Pairs V) :
    Toggle x y (es ++ qs) (ds ++ qs) := by
  intro v
  obtain ⟨i,w,a⟩ := p v
  exact ⟨i,w,by rw [total_append,total_append,a]; grind⟩

theorem Toggle.prepend (p : Toggle x y es ds) (qs : Pairs V) :
    Toggle x y (qs ++ es) (qs ++ ds) := by
  intro v
  obtain ⟨i,w,a⟩ := p v
  exact ⟨i,w,by rw [total_append,total_append,a]; grind⟩

theorem Toggle.correct (p : Toggle x y es ds) (par : Parity z x es) : Parity z y ds := by
  intro v
  obtain ⟨i,wi,a⟩ := p v
  obtain ⟨j,wj,b⟩ := par v
  exact ⟨i+j,wi.add wj,by rw [a,b]; simp only [divergence]; grind⟩

theorem add (es : Pairs V) (x y : V) : Toggle x y es ((x,y) :: es) := by
  intro v
  exact ⟨0,.zero,by rw [total]; grind⟩

theorem remove (m : e ∈ es) (side : e = (x,y) ∨ e = (y,x)) :
    Toggle x y es (es.erase e) := by
  intro v
  rw [perm_total (List.perm_cons_erase m) _,total]
  rcases side with rfl | rfl
  · exact ⟨0-divergence v (x,y),Whole.zero.sub (integral_incidence ..),by grind⟩
  exact ⟨0,.zero,by simp only [divergence]; grind⟩

theorem insert_path (p : Parity x y ds) (es : Pairs V) : Toggle x y es (ds ++ es) := by
  intro v
  obtain ⟨i,w,a⟩ := p v
  exact ⟨i,w,by rw [total_append,a]; grind⟩


end Gap

end Orienteering.Discount
