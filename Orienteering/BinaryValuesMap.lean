import Orienteering.BinaryArcValues

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}

theorem materialize (a : es.length ≤ n)
    (h : ∀ e ∈ es, Holds b (read e).out (f e) ∧ (read e).work ≤ c) (k : Nat) :
    Fits k n b (visit (keyed read) es).out es f ∧
    (visit (keyed read) es).work ≤ visitCost n (c+2) := by
  refine ⟨⟨?_,?_⟩,visit_work (fun e m => Nat.add_le_add_right (h e m).2 2) a⟩
  · simp only [visit_out,List.length_map]; exact a
  · intro e m
    simp only [visit_out,keyed,fetch,lookup_map _ _ m]
    exact (h e m).1

omit [DecidableEq E] in
theorem sum_on (a : es.length ≤ n)
    (h : ∀ e ∈ es, Holds b (read e).out (f e) ∧ (read e).work ≤ c) :
    let w := (b+1)*n
    Holds w (total w read es).out (DP.total f es) ∧
    (total w read es).work ≤ sumCost w n c := by
  have u : Paired (fun x y : E => x = y ∧ y ∈ es) es es := by
    exact (by
      suffices ∀ ls : List E, ls ⊆ es → Paired (fun x y : E => x = y ∧ y ∈ es) ls ls from
        this es (fun _ e => e)
      intro ls
      induction ls with
      | nil => exact fun _ => .nil
      | cons y ys ih =>
        intro l
        exact .cons ⟨rfl,l List.mem_cons_self⟩ (ih (fun _ m => l (List.mem_cons_of_mem _ m))))
  apply sum_spec (b := b) u _ a
  rintro _ y ⟨rfl,m⟩
  exact h _ m

theorem constant_table (x : Holds b p y) (a : es.length ≤ n) (k : Nat) :
    Fits k n b (es.map fun e => (e,p)) es (fun _ => y) := by
  refine ⟨by rw [List.length_map]; exact a,?_⟩
  intro e m
  simp only [fetch,lookup_map _ _ m]
  exact x

end Rounding

end Flow

end Orienteering.Binary
