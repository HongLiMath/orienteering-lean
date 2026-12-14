import Orienteering.SeriesEdit
import Orienteering.SeriesLeg

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}


/-- The first edge of each move is read as the smaller virtual graph.
The final detour is removed by reading its move backwards. -/
def redirect (h x y : V) : Pairs V → Moves V
  | [] => [([],[(x,h),(h,y)])]
  | e::es => ([(x,h),(h,y)],[e,(e.2,h),(h,y)]) ::
      lifted (e :: ·) (redirect h e.2 y es)

omit [DecidableEq V] in
theorem redirect_size (h x y : V) (es : Pairs V) :
    (redirect h x y es).length = es.length + 1 := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => simp only [redirect,lifted,List.length_cons,List.length_map,ih]

def Both (I : Instance V) (A : V → Bool) (κ : Rat) (P : Pairs V → Prop) (H H' : Pairs V) :=
  Edit I A κ H H' ∧ P H ∧ P H'

theorem redirect_spec (hub : Hub I z₀ h κ) (term : A y)
    (ok : z₀.allowed x) (last : z₀.allowed y) (d : Trail x y es) (inside : z₀.Legal es) :
    Through (Both I A κ (Leg I z₀ κ x y es)) (redirect h x y es) [(x,h),(h,y)] es := by
  induction d with
  | nil x =>
    refine .rev (.step (.head _) ⟨Edit.detour I term (hub.diam _ _ ok hub.allowed),
      Leg.original I (.nil x) inside hub.nonneg,hub.via _ ok last⟩)
  | @cons v x y es d ih =>
    have first := inside _ (.head _)
    have legal : z₀.allowed v := (Bool.and_eq_true _ _ |>.mp first).2
    have rest := ih term legal last (fun e m => inside e (.tail _ m))
    have small := hub.via ((x,v)::es) ok last
    have big := (hub.via es legal last).prepend first
    have split := (Edit.split I A h (hub.diam _ _ ok legal)).right [(h,y)]
    let P := Both I A κ (Leg I z₀ κ x y ((x,v)::es))
    have tail : Through P (lifted ((x,v) :: ·) (redirect h v y es))
        ((x,v)::[(v,h),(h,y)]) ((x,v)::es) :=
      rest.lifted _ fun _ _ a => ⟨a.1.left [(x,v)],a.2.1.prepend first,a.2.2.prepend first⟩
    rw [redirect]
    exact .trans (.step (.head _) ⟨split,small,big⟩) (tail.mono (fun _ m => .tail _ m))


end Series

end Restricted

end Orienteering.Growth.Completion
