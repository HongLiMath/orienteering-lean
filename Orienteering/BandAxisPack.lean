import Orienteering.BandAxisFootprint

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

open Carve
variable {pieces : List (List (Trip V))} {k : Nat} {T E : List (Trip V)}
  {clusters : List (List V)} {ds : Pairs V} {r : Rat} {plan₀ : Carve.Plan V}

omit [DecidableEq V] in
theorem same_pack (agree : Agrees I J vs) (h : Rat) (D H m : Nat) :
    pack J h D H m vs = pack I h D H m vs := by
  induction m generalizing vs with
  | zero => rfl
  | succ m ih =>
    cases vs with
    | nil => rfl
    | cons x vs =>
      have eq (t : Nat) (y : V) (my : y ∈ x::vs) : Carve.inside J h x t y = Carve.inside I h x t y := by
        simp only [Carve.inside,agree x (.head _) y my]
      have b (t : Nat) : Carve.ball J h x (x::vs) t = Carve.ball I h x (x::vs) t :=
        List.filter_congr (eq t)
      have o (t : Nat) : outside J h x (x::vs) t = outside I h x (x::vs) t :=
        List.filter_congr (fun y my => congrArg (fun k => !k) (eq t y my))
      have same : crowd J h x (x::vs) D = crowd I h x (x::vs) D := by
        funext t
        simp only [crowd,b]
      have p : Carve.pick J h x (x::vs) D H = Carve.pick I h x (x::vs) D H := by rw [Carve.pick,Carve.pick,same]
      simp only [pack,p,o,b]
      exact congrArg (_ :: ·) (ih (agree.sub (fun _ m => (List.mem_filter.mp m).1)))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
