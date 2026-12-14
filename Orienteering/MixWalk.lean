import Orienteering.MixEnds

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

variable {τ W β : Rat} {zs ys rs : List V} {us : V → List (Atom V)}
  {L R : Discount.Gap.Slot V → Rat} {slot : DP.Slot V} {o : Plan V} {n : Nat}
  {g : Wood V} {anchors : List V} {Y : Region V}

variable (a₀ : Setup I A o l r η limit τ m js us anchors zs Y (members rs) β W L R)


def walk (I : Instance V) (A : V → Bool) (o : Plan V) (l r η : Rat) (rs : List V) :
    Nat → List (Arc V)
  | 0 => []
  | k+1 =>
    let f := atTime I A o l r η (k+1)
    let b := atTime I A o l r η k
    series I A o l r rs b f b.links ++ walk I A o l r η rs k

def countBound (N h m : Nat) := m*((h+6*N)*N)

theorem walk_size (I : Instance V) (A : V → Bool) (o : Plan V) (lo : 0 ≤ l) (order : l ≤ r)
    (η : Rat) (rs : List V) (m : Nat) :
    (walk I A o l r η rs m).length ≤ countBound I.vertices.length o.H.length m := by
  induction m with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,List.length_append,countBound,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add ih (Nat.le_trans (series_size ..)
      (Nat.mul_le_mul_right _ (size I A o.H lo order _)))

theorem start_window (a : Grid I A o.x l r η limit m js) (k : Nat) :
    Window I A o.H l r η k (atTime I A o l r η (k+1)) :=
  ⟨spanning _ a.fixed a.sides.2.2 _ _,Nat.le_refl _,fun _ _ e => .inl e,
   fun _ _ e _ => e,fun _ c _ => c⟩

include a₀ in
theorem Setup.walk_to (le : k ≤ m)
    (target : slot.target = reward I o.x o.y zs)
    (base : slot.base = 2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)))
    (items : walk I A o l r η rs k ⊆ slot.menu) :
    Bridge slot (4*l)
      (budget I A o l η τ us anchors zs W L R (o.H.length+6*I.vertices.length+1))
      (score I A o l r rs (atTime I A o l r η k))
      (score I A o l r rs (finish I o.H (run I A r).periods)) := by
  have a := a₀.grid
  obtain ⟨lo,order,hi⟩ := a.sides
  induction k with
  | zero =>
    rw [atTime,show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul,right I A _ lo hi]
    exact .stop _
  | succ k ih =>
    rw [walk] at items
    have prev : k ≤ m := Nat.le_trans (Nat.le_succ k) le
    have first := a₀.path (start_window a k) prev (size I A o.H lo order _)
      (es := (atTime I A o l r η k).links)
      (fun _ e => .inl e) (fun _ e => .inr e) target base
      (fun _ e => items (List.mem_append.mpr (.inl e)))
    exact first.append (ih prev (fun _ e => items (List.mem_append.mpr (.inr e))))

include a₀ in
theorem Setup.exchange
    (target : slot.target = reward I o.x o.y zs)
    (base : slot.base = 2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)))
    (items : walk I A o l r η rs m ⊆ slot.menu) :
    Bridge slot (4*l)
      (budget I A o l η τ us anchors zs W L R (o.H.length+6*I.vertices.length+1))
      (score I A o l r rs (finish I o.H (run I A l).periods))
      (score I A o l r rs (finish I o.H (run I A r).periods)) := by
  have b := a₀.walk_to (Nat.le_refl m) target base items
  rw [atTime,left a₀.grid.fixed o.H a₀.grid.sides.1 a₀.grid.reach] at b
  exact b


end Mix

end Orienteering.Growth.Completion
