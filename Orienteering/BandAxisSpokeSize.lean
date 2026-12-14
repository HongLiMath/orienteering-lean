import Orienteering.BandAxisEveryPair

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}


def weight (ts : List (Trip V)) := (arcs ts).length + 2*ts.length

omit [DecidableEq V] in
theorem redirect_le (h x y : V) (es : Pairs V) :
    Payload.Bounded (redirect h x y es) (es.length + 2) := by
  induction es generalizing x with
  | nil => simp [Payload.Bounded,redirect]
  | cons e es ih =>
    intro p m
    rw [redirect] at m
    rcases List.mem_cons.mp m with rfl | k
    · simp
    exact Payload.lift _ (ih e.2) (fun _ r => by simp only [List.length_cons]; omega) p k

omit [DecidableEq V] in
theorem spokes_le (h : V) (ts : List (Trip V)) :
    (spokes h ts).length ≤ weight ts := by
  have z : (spokes h ts).length ≤ ts.length*2 := flat_bound (fun _ _ => Nat.le_refl _)
  refine Nat.le_trans z ?_
  unfold weight
  omega

omit [DecidableEq V] in
theorem convert_le (h : V) (ts : List (Trip V)) :
    Payload.Bounded (convert h ts) (weight ts) := by
  induction ts with
  | nil => simp [Payload.Bounded,convert]
  | cons t ts ih =>
    rw [convert]
    have eq : weight (t::ts) = t.arcs.length+2+weight ts := by
      simp only [weight,arcs,List.flatMap_cons,List.length_append,List.length_cons]; omega
    rw [eq]
    refine Payload.append (Payload.lift (· ++ arcs ts) (redirect_le h t.src t.dst t.arcs) ?_)
      (Payload.lift _ ih ?_)
    · intro es le
      rw [List.length_append]
      unfold weight
      omega
    intro es le
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

omit [DecidableEq V] in
theorem connect_le (h : V) (ts us : List (Trip V)) :
    Payload.Bounded (connect h ts us) (weight ts + weight us) := by
  apply Payload.append (Payload.mono (convert_le h _) (Nat.le_add_right ..))
  intro p m
  rcases List.mem_cons.mp m with rfl | k
  · exact ⟨Nat.le_trans (spokes_le ..) (Nat.le_add_right ..),
      Nat.le_trans (spokes_le ..) (Nat.le_add_left ..)⟩
  exact Payload.mono (convert_le h _) (Nat.le_add_left ..) p k

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
