import Orienteering.RoundingRun
import Orienteering.HybridFind

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Prune Growth.Param Growth.Param.Wood
variable {f : Wood V} {D : Region V} {b : Block V} {all top : List (Block V)}


def ahead (I : Instance V) (f : Wood V) (x y : V) (e : V × V) :=
  decide (e.1 = x) && !paint I f e.1 e.2 y

def toward (I : Instance V) (f : Wood V) (x y : V) :=
  (oriented f).find? (ahead I f x y)

theorem found (tree : Tree f) (I : Instance V) (ne : x ≠ y) :
    ∃ z, toward I f x y = some (x,z) ∧ f.graph.edge x z ∧ ¬ side I f x z y := by
  unfold toward
  cases hit : (oriented f).find? (ahead I f x y) with
  | none =>
    obtain ⟨a,b,⟨_,_,ax,_,ab⟩,sep⟩ := tree.crossing I (J := one x)
      (p := x) (q := y) rfl (fun k => ne (Eq.symm k))
    change a = x at ax
    subst a
    have no : ¬side I f x b y := fun ok => sep (iff_of_true rfl ok)
    have bad := List.find?_eq_none.mp hit _ ((oriented_iff ..).mpr ab)
    simp [ahead] at bad
    exact False.elim (no ((paint_iff ..).mp bad))
  | some e =>
    obtain ⟨a,b⟩ := e
    have test : ahead I f x y (a,b) := List.find?_some hit
    have edge := (oriented_iff ..).mp (List.mem_of_find?_eq_some hit)
    obtain ⟨eq,p⟩ := Bool.and_eq_true _ _ |>.mp test
    have ax : a = x := of_decide_eq_true eq
    subst a
    exact ⟨b,rfl,edge,fun yes => by simp [(paint_iff ..).mpr yes] at p⟩

def follow (I : Instance V) (f : Wood V) (x y : V) : Nat → List (V × V)
  | 0 => []
  | k+1 =>
    if x = y then [] else
    match toward I f x y with
    | none => []
    | some e => e :: follow I f e.2 y k

/-- Every oriented edge separates the old endpoint from the destination. -/
inductive Spine (I : Instance V) (f : Wood V) (y : V) : V → List (V × V) → Prop where
  | nil : Spine I f y y []
  | cons {x z es} : f.graph.edge x z → ¬side I f x z y →
      Spine I f y z es → Spine I f y x ((x,z) :: es)

theorem follow_spec (tree : Tree f) (conn : Connected f.graph full D) (dx : D x) (dy : D y)
    (fuel : number I.vertices D ≤ n) : Spine I f y x (follow I f x y n) := by
  induction n generalizing D x with
  | zero =>
    have lt := number_strict (A := fun _ => False) (B := D)
      I.vertices (fun _ h => h.elim) (I.complete x) dx (fun h => h)
    omega
  | succ n ih =>
    rw [follow]
    split
    · next eq => subst x; exact .nil
    next ne =>
      obtain ⟨u,hit,e,no⟩ := found tree I ne
      have cut := tree.cut I e
      obtain ⟨a,b,edge,_,db⟩ := conn _ x y trivial dx trivial dy cut.1.2.2.1 no
      obtain ⟨_,rfl⟩ := cut.2 _ _ edge
      have lt : number I.vertices (both (rest full (side I f x b)) D) < number I.vertices D :=
        number_strict _ (fun _ t => t.2) (I.complete x) dx (fun t => t.1.2 rfl)
      rw [hit]
      exact .cons e no (ih ((conn.remove cut).restrict (fun _ _ => trivial))
        ⟨⟨trivial,cut.1.2.2.2.1⟩,db⟩ ⟨⟨trivial,no⟩,dy⟩ (by omega))

def joinPath (I : Instance V) (f : Wood V) (x y : V) := follow I f x y I.vertices.length

theorem join_spec (tree : Tree f) (I : Instance V) (x y : V) :
    Spine I f y x (joinPath I f x y) :=
  follow_spec tree tree.spanning trivial trivial (List.length_filter_le ..)

end Orienteering.Discount
