import Orienteering.BinaryTransition

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


/-- j levels have already been used and n events may remain. A single
budget w covers every subsequent row as well as both lists of roots. -/
structure Track (D b j w n : Nat) (I : Instance V) (s : State V) : Prop where
  pos : 0 < D
  den : D ≤ 2^b
  dist : ∀ x y, Scale D b (I.d x y)
  fields : Bits.Fields D b j s
  room : b+2*(j+5*n) ≤ w
  roots : s.roots.length ≤ w
  live : s.live.length+n ≤ w

omit [DecidableEq V] in
theorem Track.bound (a : Track D b j w n I s) : Bound w s := by
  have l : b+2*j ≤ w := by have := a.room; omega
  exact ⟨a.roots,Nat.le_trans (Nat.le_add_right ..) a.live,
    fun u => ((a.fields.cash u).size a.pos a.den).mono l,
    fun u => ((a.fields.age u).size a.pos a.den).mono l⟩

theorem Track.waiting (a : Track D b j w (n+1) I s)
    (t : Growth.next I s = some o) : Size w o.1 :=
  ((a.fields.offer a.dist (chosen t).2.1).size a.pos a.den).mono
    (by have := a.room; omega)

theorem Track.elapsed (a : Track D b j w (n+1) I s)
    (t : Growth.next I s = some o) : Bound w (s.advance I o.1) := by
  have v := a.fields.offer a.dist (chosen t).2.1
  have u := (a.fields.mono (Nat.le_add_right j 3)).advance (I := I) v
  have l : b+2*(j+3+1) ≤ w := by have := a.room; omega
  exact ⟨a.roots,a.bound.live,fun x => ((u.cash x).size a.pos a.den).mono l,
    fun x => ((u.age x).size a.pos a.den).mono l⟩

theorem Track.step (a : Track D b j w (n+1) I s)
    (t : Growth.next I s = some o) : Track D b (j+5) w n I (Growth.step I s o) := by
  have v := a.fields.offer a.dist (chosen t).2.1
  refine ⟨a.pos,a.den,a.dist,a.fields.step v,by have := a.room; omega,?_,?_⟩
  · simp only [Growth.step]
    cases o.2 with
    | join x y => exact Nat.le_trans (List.length_filter_le ..) a.roots
    | deactivate x => exact a.roots
  · have u := a.live
    simp only [Growth.step]
    cases o.2 with
    | join x y =>
      simp only [Growth.change,State.merge,List.length_cons,State.advance]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ (List.length_filter_le ..)) _)
        (by omega)
    | deactivate x =>
      exact Nat.le_trans (Nat.add_le_add_right (List.length_filter_le ..) _)
        (show s.live.length+n ≤ w by omega)

end Forest

end Orienteering.Binary
