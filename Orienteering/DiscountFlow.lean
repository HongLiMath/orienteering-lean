import Orienteering.MeanFlow

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


open Growth.Param
variable {p : Nat} {tree : Wood V}

def flow (I : Instance V) (tree : Wood V) (d : V × V → Rat) (bs : List (Block V))
    (qs : List (V × V)) (n p : Nat) :=
  let es := fractional I d bs qs n p
  integralize I tree (residual d bs) Prod.fst es.zipIdx bs (fun _ => amount (iterations qs n p))

/-- A finite list of unit arcs on the original graph. All requests share
the discounts. Only the total demand at each vertex is prescribed. -/
theorem flow_spec (I : Instance V) (support : Support tree bs (residual d bs))
    (lam : Nested bs) (avoid : Avoids bs qs) (pos : ∀ e, 0 ≤ residual d bs e)
    (pp : 0 < p) (r : Routes n qs ds) :
    let ps := flow I tree d bs qs n p
    (∀ v, total (divergence v) ps = total (divergence v) qs) ∧
      objective d bs 1 ps ≤ objective d bs 1 ds + total Block.weight bs / (p : Rat) ∧
      ps.length ≤ iterations qs n p * (qs.length * (n+1)) + bs.length * I.vertices.length := by
  let es := fractional I d bs qs n p
  let T := iterations qs n p
  have tp : 0 < T := iterations_pos qs n pp
  obtain ⟨lo,hi,eq⟩ := amount_ok tp
  have bal : ∀ m, demand es m = (T : Rat) * demand qs m := rounds_demand I d qs n _ _ T
  obtain ⟨net,low,len⟩ := integralize_spec I support lam avoid (fun e _ => pos e.1)
    (keys_nodup es) (fun _ _ => ⟨lo,hi⟩) (arc_balance eq bal)
  rw [due_eq,mean_bill tp] at low
  have sz : es.length ≤ T * (qs.length * (n+1)) := rounds_size I d qs n _ _ T
  rw [List.length_zipIdx] at len
  exact ⟨net,Rat.le_trans low (fractional_cost I d bs pp r),
    Nat.le_trans len (Nat.add_le_add_right sz _)⟩

end Orienteering.Discount
