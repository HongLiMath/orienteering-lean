import Orienteering.BandSpliceRow

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

/-- Replace the indicated arc by a path, one vertex at a time. Each pair
stores the graphs immediately before and after a single insertion. -/
def edits (ds : Pairs V) (z : V) : Pairs V → V → List V → List (Pairs V × Pairs V)
  | _, _, [] => []
  | es, u, v::vs =>
    (es ++ (u,z)::ds,es ++ (u,v)::(v,z)::ds) :: edits ds z (es ++ [(u,v)]) v vs

omit [DecidableEq V] in
theorem edits_size (es ds : Pairs V) (u z : V) (vs : List V) :
    (edits ds z es u vs).length = vs.length := by
  induction vs generalizing es u with
  | nil => rfl
  | cons v vs ih => rw [edits,List.length_cons,ih,List.length_cons]

theorem edit_ok (J : Instance V) (A : V → Bool) (m : (H,H') ∈ edits ds z es u vs) :
    ∃ i j, Insert J A H H' i j := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons v vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with a|a
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨u,v,splice J A es ds u v z⟩
    exact ih a

def walks (J : Instance V) (x y : V) (A : V → Bool) (lam : Rat)
    (ed : List (Pairs V × Pairs V)) :=
  ed.flatMap fun p => step J x y A lam p.1 p.2

theorem walks_size (J : Instance V) (fixed : A x) (pos : 0 ≤ lam) (y : V)
    (ds es : Pairs V) (z u : V) (vs : List V) :
    (walks J x y A lam (edits ds z es u vs)).length ≤ vs.length * J.vertices.length := by
  rw [← edits_size es ds u z vs]
  apply many_bound
  rintro ⟨H,H'⟩ m
  obtain ⟨i,j,p'⟩ := edit_ok J A m
  exact step_size p' fixed pos y

noncomputable def charge (J : Instance V) (fs : List (Frame V))
    (anchors : List V) (H : Pairs V) :=
  total (metric J) H - 4*prices fs (unit H anchors)

/-- The quota may be crossed at any insertion. The last edge to the
new vertex is never paid at the crossing itself. -/
theorem charge_le (hist : History J A lam fs s)
    (paths : Anchored J A (es ++ (u,z)::ds) anchors) (m : (H,H') ∈ edits ds z es u vs) :
    charge J fs anchors H ≤ charge J fs anchors (es ++ (u,z)::ds) + excess J u z vs := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons v vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with a|a
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      have h := direct_le J u z (v::vs)
      unfold excess
      grind
    have next := splice_anchored paths v
    have eq : es ++ [(u,v)] ++ (v,z)::ds = es ++ (u,v)::(v,z)::ds := by simp
    have credit := (splice J A es ds u v z).price hist paths
    have bill := ih (eq.symm ▸ next) a
    rw [eq] at bill
    unfold charge excess at bill ⊢
    rw [total_append,total,total] at bill
    rw [total_append,total,length]
    simp only [metric] at bill ⊢
    grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
