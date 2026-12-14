import Orienteering.BandQuotas

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}

def violation (Z : Zone V) (e : V × V) : Rat := if Z.inside e then 0 else 1

theorem inside_iff : Z.Legal es ↔ total (violation Z) es = 0 := by
  constructor
  · induction es with
    | nil => intro; rfl
    | cons e es ih =>
      intro ok
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
      rw [total,ih b,violation,if_pos a,Rat.add_zero]
  intro eq e m
  have le := one_le es (f:=violation Z)
    (fun _ _ => by unfold violation; split <;> decide) m
  by_cases a : Z.inside e
  · exact a
  rw [eq,violation,if_neg a] at le
  exact False.elim ((by decide : ¬ (1:Rat) ≤ 0) le)

/-- A request may reverse part of the comparison. Membership in a
zone is symmetric, so the reversed comparison remains available. -/
theorem legal_comparison (J : Instance V) (bs : List (Discount.Block V))
    (split : Pieces u v qs es) (le : es.length ≤ n) (ok : Z.Legal es) :
    ∃ ps, Routes n (requests u v qs) ps ∧ Z.Legal ps ∧
      objective (metric J) bs 1 ps = objective (metric J) bs 1 es := by
  obtain ⟨ps,route,eq⟩ := split.route le
  have legal : Z.Legal ps := inside_iff.mpr
    ((eq (violation Z) (by intros; simp [violation,Zone.inside,Bool.and_comm])).trans
      (inside_iff.mp ok))
  refine ⟨ps,route,legal,?_⟩
  have cut (b : Discount.Block V) : load b ps = load b es := by
    apply eq
    intro x y
    simp only [crosses]; grind
  simp only [objective,eq (metric J) J.symm,cut]

theorem constrained [DecidableEq V] (split : Pieces u v qs es)
    (le : es.length ≤ n) (ok : Z.Legal es) (fixed : A x) (pos : 0 ≤ lam)
    (bound : ∀ z, J.d x z ≤ D) (acc : 0 < h) :
    let ds := requests u v qs
    let ts := Zone.route J A lam D Z ds n h
    let bs := Zone.pool J Z (Growth.run J A lam).periods ds
    Paired ds ts ∧ Z.Legal (arcs ts) ∧
    total (metric J) (arcs ts) - rebate bs ts ≤
      objective (metric J) bs 1 es + total Discount.Block.weight bs/(h:Rat) ∧
    (arcs ts).length ≤ iterations ds n h * (ds.length * (n+1)) +
      3*J.vertices.length*J.vertices.length*J.vertices.length := by
  intro ds ts bs
  obtain ⟨ps,r,leg,eq⟩ := legal_comparison J bs split le ok
  rw [← eq]
  exact Zone.route_spec J fixed pos bound acc r leg

end Orienteering.Discount.Carve.Band.Boundary
