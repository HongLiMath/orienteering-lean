import Orienteering.BandAxisPending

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


/-- Even a guess not supported by a comparison produces trails.
We use no assumption on the divergence of the input to extraction. -/
theorem trail_out (vs : List V) (x : V) (es : Pairs V) (n : Nat) :
    Trail x (Discount.extract vs x es n).sink (Discount.extract vs x es n).trail := by
  induction n generalizing x es with
  | zero => exact .nil _
  | succ n ih =>
    rw [Discount.extract]
    split
    · exact .nil _
    split
    · exact .nil _
    next a found =>
      obtain ⟨u,v⟩ := a
      have eq : u = x := of_decide_eq_true
        (List.find?_some (p := fun e : V × V => decide (e.1 = x)) found)
      subst u
      exact .cons (ih v _)

theorem unpack (es : Pairs V) (vs us : List V) :
    (decompose es vs us).length = us.length ∧
      ∀ t ∈ decompose es vs us, Trail t.src t.dst t.arcs := by
  induction us generalizing es vs with
  | nil => simp [decompose]
  | cons x xs ih =>
    let d := Discount.extract vs x es (es.length+1)
    obtain ⟨len,paths⟩ := ih d.rest (vs.erase d.sink)
    rw [decompose,List.length_cons,List.length_cons]
    exact ⟨congrArg Nat.succ len,List.forall_mem_cons.mpr ⟨trail_out ..,paths⟩⟩

theorem pairs_size (I : Instance V) (es qs : Pairs V) :
    (pairPaths es qs).length = qs.length ∧
      ∀ t ∈ pairPaths es qs, t.arcs.length ≤ I.vertices.length := by
  obtain ⟨num,tr⟩ := unpack es (qs.map Prod.snd) (qs.map Prod.fst)
  rw [pairPaths,List.length_map,num,List.length_map]
  refine ⟨rfl,fun t mem => ?_⟩
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  have nd := (List.nodup_cons.mp (tr u m).simplify.2.1).2
  have le := nodup_bound _ _ nd (fun _ _ => I.complete _)
  rw [List.length_map] at le
  exact le

theorem group_size (I : Instance V) (A : V → Bool) (lam limit : Rat) (n p : Nat)
    (j : Group V) :
    let ts := Batch.solveGroup I A lam limit n p j
    ts.length = j.qs.length ∧ ∀ t ∈ ts, t.arcs.length ≤ I.vertices.length :=
  pairs_size I _ j.qs

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
