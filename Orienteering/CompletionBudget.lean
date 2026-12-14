import Orienteering.CompletionWindow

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

open Growth.Completion
variable {rows : V → List (Prune.Atom V)} {h : Choice V}


def combined (I : Instance V) (A : V → Bool) (lam : Rat) (h : Choice V) :=
  2*Growth.cost I (forest I A lam h) + total (metric I) h.steps

omit [DecidableEq V] in
theorem allowance (I : Instance V) (Z points : List V) (B : Nat)
    (tp : 0 ≤ t) (dp : 0 ≤ D) (pp : 0 < p) (links : List (V × V)) :
    4*((B : Rat)*t) ≤ overhead I Z points B p t D links := by
  have ub : 2*B ≤ Z.length + threshold points B := by unfold threshold; omega
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ub) tp
  simp only [Rat.natCast_mul,Rat.mul_assoc] at a
  have b := Rat.mul_nonneg (show (0 : Rat) ≤ I.vertices.length from Rat.natCast_nonneg) dp
  have c := total_nonneg links (f := metric I) (fun e _ => I.nonneg _ _)
  have d : 0 ≤ (I.vertices.length : Rat)*D/(p : Rat) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pp))]
    grind
  unfold overhead
  grind

/-- One and the same option earns the saving, pays the true forest
cost, and realizes the terminal balances. The allowance already
includes the representative charges in the case of closed walks. -/
theorem combined_bound (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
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
    (enough : 2*total (metric I) (baseline jobs links) ≤ (B : Rat)*(2*g - 2*k - 4*rad))
    (pinned : ∀ e ∈ links, e.1 ∈ Z)
    (y : V) (vs : List V) (incl : ∀ z, A z = true → z ∈ route x y vs) :
    ∃ h ∈ options I A base lam D g n p B jobs links,
      Correct A (run I A lam).periods Z jobs links h ∧
      2*combined I A lam h + 2*(I.d a r - I.d a l) + Transport.span I zs ≤
        4*length I x y vs + 8*lam*(value I (survivors I A lam h) - reward I x y vs) -
        4*Prune.Path.slack I.d (I.vertices.flatMap rows) x y vs +
        4*(Prune.Path.inside I.d (I.vertices.flatMap rows) es + overhead I Z points B p t D links) := by
  let fs := (run I A lam).periods
  obtain ⟨ok,many | cost⟩ :=
    grouped I fixed pos bound pp sep comp part ledger tp merged margin (threshold points B)
  · obtain ⟨rs,m,len,v,off⟩ := from_many (n := B) fixed pos tp gp sites merged marked many
    have valid := valid_rings term v off
    refine ⟨viaRings fs jobs links rs,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,m,rfl⟩),valid,?_⟩
    have cmp := forest_bound pos tp fixed ledger valid (ring_exceptions margin term pinned v off)
      y vs incl
    rw [List.length_map,len] at cmp
    have gain := ring_gain v pos jobs links
    rw [len] at gain
    have le := force_length I req sizes spread dev
    have ni := inner_pos (record I A pos).1 ledger es
    have np := allowance I Z points B tp (Rat.le_trans (I.nonneg x x) (bound x)) pp links
    have nonneg := Rat.mul_nonneg (show 0 ≤ (B : Rat) from Rat.natCast_nonneg) tp
    unfold Choice.saving at gain
    unfold combined
    dsimp only [fs]
    grind
  let sol := solveGroup I A lam D n p
  let h := viaFlow I fs jobs links sol
  have valid := valid_flow I fs term ok
  refine ⟨h,List.mem_cons_self,valid,?_⟩
  have cmp := forest_bound pos tp fixed ledger valid
    (flow_free I fs (sample I A lam t) margin term pinned ok) y vs incl
  have le := force_length I (ds := h.steps) (fun v => (valid.balance v).trans (req v)) sizes spread dev
  have payment : total (metric I) h.steps - h.refund ≤
      Prune.Path.inside I.d (I.vertices.flatMap rows) es + overhead I Z points B p t D links := by
    unfold h
    rw [flow_steps,total_append]
    simp only [Choice.refund,viaFlow,overhead,fs,sol]
    grind
  simp only [List.length_nil] at cmp
  unfold combined
  dsimp only [h,sol] at *
  grind


end Window

end Orienteering.Discount
