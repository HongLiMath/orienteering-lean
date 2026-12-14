import Orienteering.WindowOptions

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Window
open Batch Reserve
variable {jobs : List (Group V)} {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}
  {links zs : List (V × V)} {a l r u : V} {t g k rad D : Rat} {p B : Nat}
  {Z points : List V} {base : V → Bool} {rings : List (Ring V)}


variable {rows : V → List (Prune.Atom V)}

theorem inner_pos (h : History I A lam fs s)
    (ledger : Ledger I A lam fs s rows) (es : List (V × V)) :
    0 ≤ Prune.Path.inside I.d (I.vertices.flatMap rows) es := by
  rw [← interior_price h ledger]
  have ub := interior_le h (es := []) (ds := es)
    (fun _ pos _ => total_nonneg es (fun e _ => pos e))
  rw [← due_eq, due] at ub
  have z (b : Block V) : penalty b (load b []) = 0 := by
    simp only [load,total,penalty]
    split <;> grind
  simp only [total,z,Prune.sum_zero,Rat.zero_add] at ub
  exact ub

omit [DecidableEq V] in
theorem overhead_pos (I : Instance V) (Z points : List V) (B : Nat)
    (tp : 0 ≤ t) (dp : 0 ≤ D) (pp : 0 < p) (links : List (V × V)) :
    0 ≤ overhead I Z points B p t D links := by
  have a := Rat.mul_nonneg (show (0 : Rat) ≤ ((Z.length + threshold points B : Nat) : Rat)
    from Rat.natCast_nonneg) tp
  have b := Rat.mul_nonneg (show (0 : Rat) ≤ I.vertices.length from Rat.natCast_nonneg) dp
  have c := total_nonneg links (f := metric I) (fun e _ => I.nonneg _ _)
  have d : 0 ≤ (I.vertices.length : Rat)*D/(p : Rat) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pp))]
    grind
  unfold overhead
  grind

/-- The same selected family of walks has the required endpoints,
valid claims, and the saving forced by the reversed deviations. -/
theorem guarantee (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (sep : Disjoint jobs)
    (comp : applies jobs walks n) (part : Contained (jobs.flatMap walks) es)
    (ledger : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (tp : 0 ≤ t) (gp : 0 < g)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (margin : Margin I jobs walks Z (2*g)) (term : Terminals A jobs links Z)
    (marked : Marked jobs walks base) (sites : Sites I A base g t k rad points)
    (req : ∀ v, total (divergence v) (baseline jobs links) =
      total (divergence v) (requests l r zs))
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (spread : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2)
    (enough : 2*total (metric I) (baseline jobs links) ≤ (B : Rat)*(2*g - 2*k - 4*rad)) :
    ∃ h ∈ options I A base lam D g n p B jobs links,
      Correct A (run I A lam).periods Z jobs links h ∧
      2*(I.d a r - I.d a l) + Transport.span I zs ≤
        2*h.saving I + 4*(Prune.Path.inside I.d (I.vertices.flatMap rows) es +
          overhead I Z points B p t D links) := by
  obtain ⟨h,m,ok,alt⟩ := options_spec I fixed pos bound pp sep comp part ledger tp gp merged
    margin term marked sites B
  refine ⟨h,m,ok,?_⟩
  rcases alt with first | second
  · have le := force_length I (ds := h.steps) (fun v => (ok.balance v).trans (req v))
      sizes spread dev
    unfold Choice.saving
    grind
  have le := force_length I req sizes spread dev
  have ni := inner_pos (record I A pos).1 ledger es
  have np := overhead_pos I Z points B tp (Rat.le_trans (I.nonneg x x) (bound x)) pp links
  grind


end Window

end Orienteering.Discount
