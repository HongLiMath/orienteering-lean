import Orienteering.Reopen

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Prune Growth.Param Growth.Param.Wood
variable {f : Wood V} {D : Region V} {b : Block V} {all top : List (Block V)}

variable {c r : Block V} {io : Bool} {xs : List V} {A : V × V → Rat}


theorem reopen_spec (I : Instance V) (s : Support f all A) (avoid : Avoids all qs)
    (old : top ⊆ all) (flat : Flat top) (nd : top.Nodup)
    (bal : Balance id es top qs ones) (out : Outside id es top) :
    Restored I A all top qs es (reopen I f es top) := by
  induction top generalizing es with
  | nil =>
    rw [reopen]
    exact ⟨bal,rfl,by simp,fun _ _ => rfl,by simp⟩
  | cons b top ih =>
    have mb := old (List.mem_cons_self (a := b))
    obtain ⟨nb,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x,inp,mx⟩ := visits_single bal List.mem_cons_self false
    obtain ⟨y,outp,my⟩ := visits_single bal List.mem_cons_self true
    have path := join_spec s.tree I x y
    have st := path.stays s.tree (s.conn _ mb) mx my
    obtain ⟨bal',out'⟩ := restore_balance bal out flat nb avoid mb inp outp path.trail
      (fun e m => (st e m).2)
    have tail := ih (fun _ m => old (List.mem_cons_of_mem _ m))
      (fun a ma c mc => flat _ (List.mem_cons_of_mem _ ma) _ (List.mem_cons_of_mem _ mc))
      nd bal' out'
    rw [reopen,inp,outp]
    exact tail.prepend s mb flat nb out inp outp mx my path

def due (A : V × V → Rat) (all : List (Block V)) (es : List (V × V)) :=
  total A es + total (fun b => penalty b (load b es)) all

omit [DecidableEq V] in
theorem Restored.due_eq {bs : List (Block V)} (h : Restored I A all top qs es ds)
    (nest : Nesting all bs top) : due A all ds = due A bs es := by
  unfold due
  rw [h.cost,nest.saved (fun c => penalty c (load c ds)) (fun c mc b mb inc => by
    simp only [penalty,if_pos (h.free _ mc _ mb inc)])]
  exact congrArg (total A es + ·) (congr_total _ (fun b m => congrArg (penalty b)
    (h.same _ (nest.constant m))))

theorem Restored.net (h : Restored I A all top qs es ds) (x : V) :
    total (divergence x) ds = total (divergence x) qs := by
  have eq := h.bal.matchDemand (fun y => decide (y = x)) (by simp [ConstantOn])
  rw [flux_ones] at eq
  simpa only [demand,bit,decide_eq_true_eq,divergence] using eq

end Orienteering.Discount
