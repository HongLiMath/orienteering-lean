import Orienteering.MergedEdge

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}


def stopAt (I : Instance V) (x : V) (g : Rat) : List (V × V) → Trip V
  | [] => ⟨x,x,[]⟩
  | e :: es =>
    if g ≤ metric I e then ⟨x,e.2,[e]⟩ else
    let p := stopAt I e.2 (g - metric I e) es
    ⟨x,p.dst,e :: p.arcs⟩

omit [DecidableEq V]

theorem endpoint (I : Instance V) (p : Trail x y es) : I.d x y ≤ total (metric I) es := by
  induction p with
  | nil => rw [I.diag,total]; exact Rat.le_refl
  | @cons z x y es q ih =>
    have := I.triangle x z y
    rw [total]; unfold metric at *; dsimp only; grind

theorem stop_spec (I : Instance V) (p : Trail x y es) (mx : b.mask x)
    (inside : ∀ e ∈ es, b.mask e.2)
    (small : ∀ e ∈ es, metric I e ≤ 2*t)
    (pos : 0 < g) (far : g ≤ total (metric I) es) :
    let q := stopAt I x g es
    q.src = x ∧ b.mask q.dst ∧ Trail q.src q.dst q.arcs ∧
      q.arcs.Sublist es ∧ g ≤ total (metric I) q.arcs ∧ total (metric I) q.arcs ≤ g+2*t := by
  induction p generalizing g with
  | nil => rw [total] at far; grind
  | @cons z x y es path ih =>
    obtain ⟨mz,ins⟩ := List.forall_mem_cons.mp inside
    obtain ⟨le,sm⟩ := List.forall_mem_cons.mp small
    rw [stopAt]
    split
    · next h =>
      refine ⟨rfl,mz,.cons (.nil z),(List.nil_sublist _).cons₂ _,?_⟩
      simp only [total]; grind
    next gt =>
      rw [total] at far
      obtain ⟨eq,dst,r,sub,l,u⟩ := ih mz ins sm (g := g - metric I (x,z)) (by grind) (by grind)
      rw [eq] at r
      refine ⟨rfl,dst,.cons r,sub.cons₂ _,?_⟩
      simp only [total]; grind

end Reserve
namespace Reserve
theorem tree_price (h : History I A lam fs s) (edges : ∀ e ∈ es, (graph fs).edge e.1 e.2) :
    total (metric I) es =
      total (fun c => c.weight * load c es) (increments fs) := by
  have z : total (residual (metric I) (increments fs)) es = 0 := by
    refine Eq.trans ?_ (Prune.sum_zero es)
    apply congr_total
    rintro ⟨x,y⟩ m
    have e := edges _ m
    simp only [residual,metric,incremental_price h,h.tight e]
    grind
  rw [residual_sum] at z
  grind


end Reserve

end Orienteering.Discount
