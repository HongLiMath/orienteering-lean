import Orienteering.BandAxisBreak

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}


def putGap (x z : V) (es : Pairs V) (ps : List (Part V)) :=
  match es with
  | [] => ps
  | _::_ => Part.gap (x,z)::ps

theorem Sequence.put (s : Sequence c I a g z y gs ps ds n) (tr : Trail x z fs) :
    Sequence c I a g x y (fs++gs) (putGap x z fs ps) ds n := by
  cases fs with
  | nil => cases tr; exact s
  | cons => exact .gap tr (by simp) s

omit [DecidableEq V] in
theorem put_eq (x z : V) (es : Pairs V) (ps : List (Part V)) :
    let p := putGap x z es ps
    p.length ≤ ps.length+1 ∧ windows p = windows ps ∧
    centres p = centres ps ∧ reversals p = reversals ps ∧ links p = links ps := by
  cases es <;> simp [putGap,windows,centres,reversals,links]

theorem change_first (s : Sequence c I a g z y gs ps ds n)
    (away : X ∉ chain z gs) (u Y : V) :
    (markers u Y ps).Sublist (markers X Y ps) := by
  have ne : ∀ e ∈ gaps ps, e.1 ≠ X :=
    fun e m eq => away (eq ▸ (s.ends e m).1)
  unfold markers
  revert ne
  generalize gaps ps = bs
  induction bs with
  | nil => exact fun _ => .slnil
  | cons e bs ih =>
    intro ne
    obtain ⟨h,r⟩ := List.forall_mem_cons.mp ne
    rw [List.flatMap_cons,List.flatMap_cons]
    refine List.Sublist.append ?_ (ih r)
    unfold ends
    rw [if_neg h]
    split
    · exact List.sublist_append_right _ _
    exact List.Sublist.refl _

theorem add_fragment (X Y u v x z : V) (fs gs : Pairs V)
    (tail : (markers v Y ps).Sublist (markers X Y ps)) :
    (markers X u (putGap x u fs []) ++ markers v Y (putGap v z gs ps)).Sublist
      (markers X Y (.gap (x,z)::ps)) := by
  have l : (markers X u (putGap x u fs [])).Sublist (if x = X then [] else [x]) := by
    cases fs <;> simp [putGap,markers,gaps,ends]
  have r : (markers v Y (putGap v z gs ps)).Sublist
      ((if z = Y then [] else [z]) ++ markers X Y ps) := by
    cases gs with
    | nil => exact List.sublist_append_of_sublist_right tail
    | cons =>
      simp only [putGap,markers,gaps,List.flatMap_cons,ends,if_true,List.nil_append]
      exact tail.append_left _
  unfold markers
  rw [gaps,List.flatMap_cons,ends,List.append_assoc]
  exact l.append r

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
