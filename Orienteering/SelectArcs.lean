import Orienteering.ReopenAll
import Orienteering.ParamDischarge

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E] [DecidableEq V]


def selected (ends : E → V × V) (es : List E) (w : E → Rat) :=
  (es.filter (fun e => decide (w e = 1))).map ends

theorem select_sum (bin : binary es w) (ends : E → V × V) (A : V × V → Rat) :
    total A (selected ends es w) = total (fun e => w e * A (ends e)) es := by
  unfold selected
  induction es with
  | nil => rfl
  | cons e es ih =>
    have tail := ih (fun a m => bin a (List.mem_cons_of_mem _ m))
    rcases bin e List.mem_cons_self with eq | eq <;>
      simp only [List.filter_cons,decide_eq_true_eq,total,eq] <;>
      split <;> simp only [List.map_cons,total,tail] <;> grind

theorem select_balance (bin : binary es w) (bal : Balance ends es top qs w) :
    Balance id (selected ends es w) top qs ones := by
  constructor
  · intro m ok
    rw [flux_ones,demand,select_sum bin]
    exact bal.matchDemand _ ok
  intro b m io
  unfold flowAt
  simp only [ones,id,Rat.one_mul]
  rw [select_sum bin]
  exact bal.unit _ m _

theorem select_outside (out : Outside ends es top) (w : E → Rat) :
    Outside id (selected ends es w) top := by
  intro b mb e me
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp me
  exact out b mb _ (List.mem_filter.mp k).1

theorem select_cost (bin : binary es w) (ends : E → V × V)
    (A : V × V → Rat) (bs : List (Block V)) :
    due A bs (selected ends es w) = bill ends (fun e => A (ends e)) es bs w := by
  simp only [due,bill,load,select_sum bin,mass]

theorem select_size (ends : E → V × V) (es : List E) (w : E → Rat) :
    (selected ends es w).length ≤ es.length := by
  rw [selected,List.length_map]; exact List.length_filter_le ..

end Orienteering.Discount
