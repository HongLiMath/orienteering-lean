import Orienteering.BandAxisAgree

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

variable {ps : List (Part V)} {bs : Pairs V} {o : List V}

def roots : List (Part V) → List V
  | [] => []
  | .gap _ :: ps => roots ps
  | .win _ h _ :: ps => h.pins ++ roots ps

def mandatory (x y : V) (w : Guess V) := x :: y :: (posts x y w ++ roots w.steps)

/-- Description of the comparison windows before any samples have
been chosen. Here bs lists the gaps of the entire interval, including
when we recurse on its suffix. The final index bounds the sum of
the numbers of requests and connectors over all windows. -/
inductive Windows (c : Parameters) (I : Instance V) (a x y : V)
    (g : Rat) (vs : List V) (bs : Pairs V) :
    List (Part V) → Pairs V → Nat → Prop where
  | stop : Windows c I a x y g vs bs [] [] 0
  | gap {e : V × V} {ps ds l} : e.2 = beginAt y ps →
      Windows c I a x y g vs bs ps ds l →
      Windows c I a x y g vs bs (.gap e :: ps) ds l
  | win {z ps h qs es ds l M R} :
      Stable I g ((c.C:Rat)*g) ((c.K:Rat)*g) c.D c.H (I.vertices.length+1) M
        z (beginAt y ps) qs es h →
      chain z es ⊆ vs →
      BeforeOrAfter x y bs vs (chain z es) →
      (∀ u ∈ chain z es, ∀ v ∈ centres ps, 8*g < I.d u v) →
      qs.length ≤ M →
      (∀ e ∈ qs, e.1 ∈ chain z es ∧ e.2 ∈ chain z es) →
      (∀ e ∈ qs, I.d e.1 e.2 ≤ R) →
      qs.Pairwise (fun e f => I.d a f.1 + 3*R ≤ I.d a e.1) →
      (∀ e ∈ qs, 2*(I.d a e.2 - I.d a e.1) < I.d e.1 e.2) →
      Windows c I a x y g vs bs ps ds l →
      Windows c I a x y g vs bs (.win z h qs :: ps) (es++ds) (M+l)

omit [DecidableEq V] in
theorem root_subset (ps : List (Part V)) : centres ps ⊆ roots ps := by
  induction ps with
  | nil => exact List.Subset.refl _
  | cons t ps ih =>
    cases t with
    | gap => exact ih
    | win =>
      intro z m
      rcases List.mem_append.mp m with l|r
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl l)))
      exact List.mem_append.mpr (.inr (ih r))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
