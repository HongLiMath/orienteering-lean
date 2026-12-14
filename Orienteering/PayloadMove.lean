import Orienteering.PayloadReturn

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Discount Loops Virtual
variable {ts us rs : List (Trip V)} {p : Pairs V × Pairs V} {ms ns : Moves V}

omit [DecidableEq V] in
theorem mono (h : Bounded ms n) (le : n ≤ m) : Bounded ms m := fun p a =>
  ⟨Nat.le_trans (h p a).1 le,Nat.le_trans (h p a).2 le⟩

omit [DecidableEq V] in
theorem append (h : Bounded ms n) (k : Bounded ns n) : Bounded (ms++ns) n :=
  fun p a => (List.mem_append.mp a).elim (h p) (k p)

omit [DecidableEq V] in
theorem lift (f : Pairs V → Pairs V) (h : Bounded ms n)
    (g : ∀ es : Pairs V, es.length ≤ n → (f es).length ≤ m) : Bounded (Series.lifted f ms) m := by
  intro p a
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp a
  exact ⟨g _ (h q mem).1,g _ (h q mem).2⟩

omit [DecidableEq V] in
theorem expand_bound (x y : V) (es : Pairs V) :
    Bounded (Loops.expand x y es) es.length := by
  induction es generalizing x with
  | nil => simp [Loops.expand,Bounded]
  | cons e es ih =>
    cases es with
    | nil => simp [Loops.expand,Bounded]
    | cons f es =>
      intro p m
      rw [Loops.expand] at m
      rcases List.mem_cons.mp m with rfl|m
      · simp
      exact lift (e :: ·) (ih e.2) (fun _ a => Nat.succ_le_succ a) p m

omit [DecidableEq V] in
theorem attach_bound (z : Trip V) : Bounded (Loops.attach z) z.arcs.length := by
  unfold Loops.attach
  split
  · simp [Bounded]
  · next h =>
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · have a : 0 < z.arcs.length := List.length_pos_iff.mpr (by simpa using h)
      exact ⟨Nat.zero_le _,a⟩
    exact expand_bound _ _ _ p m

omit [DecidableEq V] in
theorem put_bound (H : Pairs V) (ts : List (Trip V)) :
    Bounded (Loops.put H ts) (H.length+(arcs ts).length) := by
  induction ts generalizing H with
  | nil => simp [Bounded,Loops.put]
  | cons z ts ih =>
    rw [Loops.put]
    have eq : (arcs (z::ts)).length = z.arcs.length + (arcs ts).length :=
      List.length_append
    rw [eq]
    refine append (lift _ (attach_bound z) ?_) (mono (ih _) ?_)
    · intro es h
      rw [List.length_append]
      omega
    rw [List.length_append]
    omega

end Orienteering.Growth.Completion.Payload
