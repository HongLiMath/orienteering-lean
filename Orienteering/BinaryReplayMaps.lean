import Orienteering.BinarySameOutput

namespace Orienteering.Binary

namespace Mixing
open Growth Growth.Meter
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {X Y : Type} {k m n w i j h : Nat} {x y : Result X}
    {a b c d : Result (List X)} {xs : List X}

theorem sim_walk {u v : X → Result Y} (h : ∀ r, Sim n w (u r) (v r)) (xs : List X) :
    Sim n w (Meter.walk u xs) (Meter.walk v xs) := by
  induction xs with
  | nil => exact Sim.same n w ⟨[],1⟩ 
  | cons x xs ih =>
    intro l
    simp only [Meter.walk] at l
    obtain ⟨a,b⟩ := h x (by omega)
    obtain ⟨e,t⟩ := ih (by omega)
    simp only [Meter.walk,a,e,true_and]
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add b t) (unit_le ..)

theorem sim_collect {u v : X → Result (List Y)} (h : ∀ r, Sim n w (u r) (v r)) (xs : List X) :
    Sim n w (Evaluation.collect u xs) (Evaluation.collect v xs) := by
  induction xs with
  | nil => exact Sim.same n w ⟨[],1⟩
  | cons x xs ih =>
    intro l
    simp only [Evaluation.collect] at l
    obtain ⟨a,b⟩ := h x (by omega)
    obtain ⟨e,t⟩ := ih (by omega)
    simp only [Evaluation.collect,a,e,true_and]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b (unit_le ..)) (unit_le ..)) t

theorem sim_blocks {V : Type} [DecidableEq V] {u v : List V → Result (List X)}
    (I : Instance V) (fs : List (Frame V)) (s : Growth.State V) (j : Nat)
    (h : ∀ r, Sim n w (u r) (v r)) :
    Sim n w (allBlocks I fs s j u) (allBlocks I fs s j v) :=
  (sim_collect h _).charge _
end Mixing

end Orienteering.Binary
