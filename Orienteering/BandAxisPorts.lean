import Orienteering.BandAxisResolve

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


open Carve.Band.Boundary

def gaps : List (Part V) → List (V × V)
  | [] => []
  | .gap e :: ps => e :: gaps ps
  | .win _ _ _ :: ps => gaps ps

def ends (x y : V) (e : V × V) :=
  (if e.1 = x then [] else [e.1]) ++ (if e.2 = y then [] else [e.2])

def posts (x y : V) (w : Guess V) := (gaps w.steps).flatMap (ends x y)

theorem slots (I : Instance V) (s : Settings V) (w : Guess V) :
    (board s I w).gaps = (gaps w.steps).map (slot s.p s.x s.y s.β) := by
  cases w with
  | mk aa bb ps =>
    simp only [board]
    induction ps with
    | nil => rfl
    | cons t ps ih =>
      cases t with
      | gap e => exact congrArg (_ :: ·) ih
      | win => exact ih

theorem sides_eq (I : Instance V) (s : Settings V) (w : Guess V) :
    (board s I w).gaps.flatMap (sides s) = posts s.x s.y w := by
  rw [slots]
  unfold posts
  rw [List.flatMap_map]
  rfl

theorem allows (I : Instance V) (s : Settings V) (w : Guess V) :
    (plan s I w).allowed = legal s.p (posts s.x s.y w) s.β := by
  simp only [plan,sides_eq]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
