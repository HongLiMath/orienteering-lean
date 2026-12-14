import Orienteering.Zone

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Zone
variable {z : Zone V} {p : Nat} {D M : Rat} {ts : List (Trip V)}


def inside (z : Zone V) (e : V × V) := z.allowed e.1 && z.allowed e.2
def Legal (z : Zone V) (es : List (V × V)) := ∀ e ∈ es, z.inside e

def charged (I : Instance V) (z : Zone V) (M : Rat) (e : V × V) :=
  metric I e + if z.inside e then 0 else M

omit [DecidableEq V] in
theorem charged_eq (I : Instance V) (M : Rat) (bs : List (Block V)) (h : z.Legal es) :
    objective (charged I z M) bs 1 es = objective (metric I) bs 1 es := by
  have eq : total (charged I z M) es = total (metric I) es := by
    apply congr_total
    intro e m
    simp only [charged,if_pos (h _ m),Rat.add_zero]
  unfold objective
  rw [eq]

omit [DecidableEq V] in
theorem difference (I : Instance V) (z : Zone V) (M : Rat) (bs : List (Block V)) (e : V × V) :
    residual (charged I z M) bs e =
      residual (metric I) bs e + if z.inside e then 0 else M := by
  unfold residual charged
  grind

omit [DecidableEq V] in
theorem inside_of_low (pos : ∀ e, 0 ≤ residual (metric I) bs e)
    (mp : 0 ≤ M) (low : objective (charged I z M) bs 1 es < M) : z.Legal es := by
  rw [← due_eq,due] at low
  have nonneg := total_nonneg bs (f := fun b => penalty b (load b es))
    (fun _ _ => penalty_nonneg ..)
  intro e me
  have le := one_le es (f := residual (charged I z M) bs)
    (fun a _ => by rw [difference]; have := pos a; split <;> grind) me
  rw [difference] at le
  have := pos e
  split at le
  · assumption
  grind

theorem price_support (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (z : Zone V) (qs : List (V × V)) (M : Rat) :
    let bs := pool I z (run I A lam).periods qs
    Support (completeTree I A lam) bs (residual (charged I z M) bs) := by
  have h := (record I A pos).1
  refine ⟨complete_tree I fixed pos,?_,?_⟩
  · intro b m
    exact h.subtree (source (List.mem_filter.mp (List.mem_filter.mp m).1).1 _)
  intro b m e edge mx my
  obtain ⟨u,v⟩ := e
  have k := accepts_iff.mp (List.mem_filter.mp m).2
  have yes : z.inside (u,v) := Bool.and_eq_true _ _ |>.mpr ⟨(k _ mx).1,(k _ my).1⟩
  rw [difference,zero h m edge mx my,if_pos yes,Rat.zero_add]


end Zone

end Orienteering.Discount
