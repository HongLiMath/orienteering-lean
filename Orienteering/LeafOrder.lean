import Orienteering.LeafPart

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

/-- The actual list of vertices determines every intermediate set. -/
inductive Order (P : Region V → V → Prop) : Region V → Region V → List V → Prop
  | stop (U) : Order P U U []
  | del {U Z v vs} : U v → P U v → Order P (rest U (one v)) Z vs → Order P U Z (v :: vs)

variable {P Q : Region V → V → Prop}

section
omit [DecidableEq V]

theorem Order.steps (h : Order P U Z vs) : Steps P U Z := by
  induction h with
  | stop => exact .stop _
  | del a b _ ih => exact .del a b ih

theorem Order.thenDo (a : Order P U F xs) (b : Order P F Z ys) : Order P U Z (xs ++ ys) := by
  induction a with
  | stop => exact b
  | del live step _ ih => exact .del live step (ih b)

theorem Order.weaken (h : Order P F Z vs) (sub : Prune.Sub F U)
    (change : ∀ {W v}, Prune.Sub W U → Prune.Sub Z W → P W v → Q W v) :
    Order Q F Z vs := by
  induction h with
  | stop => exact .stop _
  | del live step tail ih =>
    exact .del live (change sub (Steps.sub (.del live step tail.steps)) step)
      (ih (fun _ f => sub f.1) change)

theorem Order.promote (h : Order (Good T E U S) F Z vs)
    (up : Prune.Sub F U) (conn : Connected E F full)
    (change : ∀ {W v}, Prune.Sub W U → Prune.Sub Z W → Connected E W full →
      Good T E U S W v → P W v) : Order P F Z vs := by
  induction h with
  | stop => exact .stop _
  | del live step tail ih =>
    refine .del live (change up (Steps.sub (.del live step tail.steps)) conn step) ?_
    obtain ⟨x,y,he⟩ := step.leaf
    exact ih (fun _ hf => up hf.1) (conn.remove he) change

def states (U : Region V) : List V → List (Region V × V)
  | [] => []
  | v :: vs => (U,v) :: states (rest U (one v)) vs

theorem Order.trace (h : Order P U Z vs) : Trace P U Z (states U vs) := by
  induction h with
  | stop => exact .stop _
  | del live step _ ih => exact .del live step ih

theorem Order.size (h : Order P U Z vs) (I : Instance V) :
    vs.length + number I.vertices Z ≤ number I.vertices U := by
  induction h with
  | stop => simp
  | @del U Z v vs live _ _ ih =>
    have lt : number I.vertices (rest U (one v)) < number I.vertices U :=
      number_strict _ (fun _ t => t.1) (I.complete v) live (fun t => t.2 rfl)
    rw [List.length_cons]; omega

theorem Order.length (h : Order P U Z vs) (I : Instance V) : vs.length ≤ I.vertices.length := by
  have := h.size I
  have : number I.vertices U ≤ I.vertices.length := List.length_filter_le _ _
  omega

end

end Wood

end Orienteering.Growth.Param
