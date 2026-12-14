import Orienteering.SelectArcs

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

open Growth.Param
variable {tree : Wood V} {all : List (Block V)} {qs : List (V × V)} {A : V × V → Rat}

def integralize (I : Instance V) (tree : Wood V) (A : V × V → Rat)
    (ends : E → V × V) (es : List E) (all : List (Block V)) (w : E → Rat) :=
  let z := State.run I ends (fun e => A (ends e)) ⟨es,all,[],w⟩ (2*(all.length + es.length)+1)
  reopen I tree (selected ends z.es z.w) z.top

theorem integralize_spec (I : Instance V) (support : Support tree all A)
    (lam : Nested all) (avoid : Avoids all qs) (pos : ∀ e ∈ es, 0 ≤ A (ends e))
    (nd : es.Nodup) (box : boxed es w) (bal : Balance ends es [] qs w) :
    let ps := integralize I tree A ends es all w
    (∀ v, total (divergence v) ps = total (divergence v) qs) ∧
      due A all ps ≤ bill ends (fun e => A (ends e)) es all w ∧
      ps.length ≤ es.length + all.length * I.vertices.length := by
  let start : State V E := ⟨es,all,[],w⟩
  let z := State.run I ends (fun e => A (ends e)) start (2*(all.length + es.length)+1)
  have good : State.Valid ends es all qs start :=
    ⟨nd,fun _ m => m,box,bal,by simp [Outside,start],Nesting.start all⟩
  obtain ⟨valid,bin,low⟩ := State.run_spec I (f := fun e => A (ends e))
    good lam avoid pos (State.rank_bound ends start)
  have ok : State.Valid ends es all qs z := valid
  have integer : binary z.es z.w := bin
  have result := reopen_spec I support avoid ok.nest.old ok.nest.flat ok.nest.once
    (select_balance integer ok.bal) (select_outside ok.out z.w)
  refine ⟨result.net,?_,?_⟩
  · change due A all (reopen I tree (selected ends z.es z.w) z.top) ≤ _
    rw [result.due_eq ok.nest,select_cost integer]
    exact low
  · have u := result.size
    have len := select_size ends z.es z.w
    have count := nodup_length ok.nd ok.keys
    have small : z.top.length ≤ all.length := by
      classical
      exact nodup_length ok.nest.once ok.nest.old
    exact Nat.le_trans u (Nat.add_le_add (Nat.le_trans len count) (Nat.mul_le_mul_right _ small))

end Orienteering.Discount
