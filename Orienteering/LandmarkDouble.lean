import Orienteering.LandmarkProfit

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}


def paired : List (Trip V) → List (Trip V) → List (Trip V)
  | t::ts, u::us => ⟨t.src,t.src,t.arcs ++ backwards u.arcs⟩ :: paired ts us
  | _, _ => []

def Rings (Z : Zone V) (pins : List V) (ts : List (Trip V)) :=
  ∀ t ∈ ts, t.src ∈ pins ∧ Z.allowed t.src ∧ t.dst = t.src ∧
    Trail t.src t.src t.arcs ∧ Z.Legal t.arcs

def Starts (Z : Zone V) (pins : List V) (qs : Pairs V) :=
  ∀ e ∈ qs, e.1 ∈ pins ∧ Z.allowed e.1

theorem paired_perm (same : served ts = served us) :
    (arcs (paired ts us)).Perm (arcs ts ++ backwards (arcs us)) := by
  induction ts generalizing us with
  | nil =>
    simp [served] at same
    subst us
    exact .nil
  | cons t ts ih =>
    cases us with
    | nil => simp [served] at same
    | cons a us =>
      have h := ih (List.cons.inj same).2
      change ((t.arcs ++ backwards a.arcs) ++ arcs (paired ts us)).Perm
        ((t.arcs ++ arcs ts) ++ backwards (a.arcs ++ arcs us))
      have rev : backwards (a.arcs ++ arcs us) = backwards (arcs us) ++ backwards a.arcs :=
        by simp [backwards]
      rw [rev,List.append_assoc,List.append_assoc,← List.append_assoc (arcs ts)]
      exact ((h.append_left _).trans List.perm_append_comm).append_left _

theorem paired_rings (same : served ts = served us) (l : ValidTrips Z ts)
    (r : ValidTrips Z us) (good : Starts Z pins (served ts)) :
    Rings Z pins (paired ts us) := by
  induction ts generalizing us with
  | nil => simp [Rings,paired]
  | cons t ts ih =>
    cases us with
    | nil => simp [served] at same
    | cons a us =>
      have align := List.cons.inj same
      have eq : t.src = a.src ∧ t.dst = a.dst := Prod.mk.inj align.1
      intro q mem
      rcases List.mem_cons.mp mem with rfl | m
      · have p := good _ (.head _)
        have L := l t (.head _)
        have R := r a (.head _)
        have path : Trail t.dst t.src (backwards a.arcs) := by rw [eq.1,eq.2]; exact R.1.reverse
        exact ⟨p.1,p.2,rfl,L.1.append path,legal_join L.2 (back_legal R.2)⟩
      exact ih align.2 (fun q m => l q (.tail _ m)) (fun q m => r q (.tail _ m))
        (fun e m => good e (.tail _ m)) q m

end Orienteering.Discount.Landmark
