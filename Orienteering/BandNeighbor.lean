import Orienteering.BandPrecision

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}

def mesh (J : Instance V) (x : V) (m : Nat) := cap J x / ((m+1:Nat):Rat)

omit [DecidableEq V] in
theorem mesh_budget (nn : 0 ≤ t) (m : mask I p [u,v] t x) :
    let J := common I p x [u,v] t nn
    (J.vertices.length:Rat) * mesh J x (ticks I.vertices.length) ≤ t := by
  intro J
  let N := ticks I.vertices.length
  have pos := Rat.natCast_pos.mpr (Nat.succ_pos N)
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.mul_assoc,mesh,Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm t]
  exact total_radius nn m

theorem adjacent (J : Instance V) (A : V → Bool) (x : V) (m : Nat)
    (pair : Consecutive (rates J A x m) l r) :
    Adjacent J l r (cap J x) (mesh J x m) := by
  have pos := Rat.natCast_pos.mpr (Nat.succ_pos m)
  have eq : mesh J x m * ((m+1:Nat):Rat) = cap J x := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have nn : 0 ≤ mesh J x m := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.zero_mul,eq]
    exact Rat.le_trans (J.nonneg x x) (cap_bound J x x)
  apply capped (I:=J) (A:=A) (js:=[job J A]) (.head _) pair nn
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pos)]; exact Rat.le_refl

/-- Reprice the forest on the right at the left multiplier, retaining
the virtual edges and the actual dual ledger from the right run. -/
theorem reprice (hist : History J A r fs s) (lg : Ledger J A r fs s rows)
    (fixed : A x) (span : ∀ w, s.rep w = s.rep x) (paths : Anchored J A es anchors)
    (incl : ∀ z, A z = true → z ∈ route x y xs)
    (adj : Adjacent J l r (cap J x) η) :
    let us := Growth.Completion.keep J es fs
    Growth.cost J (real J es fs us) + 2*prices fs (unit es anchors) ≤
      length J x y xs + 2*l*(value J us - reward J x y xs) -
      slack J.d (J.vertices.flatMap rows) x y xs + 2*((J.vertices.length:Rat)*η) := by
  intro us
  let X := vertices x y xs
  have spec := lg.comparison hist x y xs (List.nil_sublist _)
  have ends := lg.endpoints hist (D:=X) (x:=x) (y:=y) (.head _)
    (.tail _ (List.mem_append.mpr (.inr (.head _))))
  have timing := spec.endpoints_paid ends
  have equation := spec.spec.1
  have pr := Growth.Completion.pruned hist es
  have deg := forest_cost pr fixed span paths
  rw [lg.met_eq] at deg
  have alloc := lg.earlier hist adj (hist.deadline fixed (cap_bound J x)) (X:=X) incl
  have pay := ordinary_payment (F:=members us) alloc (by
    intro w
    by_cases m : members us w
    · exact .inl m
    exact .inr (.inl (pr.all.cover trivial m)))
  dsimp only [X,us] at equation timing pay ⊢
  rw [Strip.same_value,Strip.actual]
  unfold members at pay deg
  rw [Rat.mul_assoc 2 l]
  grind

end Orienteering.Discount.Carve.Band.Boundary
