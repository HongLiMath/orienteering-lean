import Orienteering.LeafRun

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

/-- Charge one visit per recursion node, including both children. -/
def calls (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) : Nat → Nat
  | 0 => 1
  | n+1 =>
    match pick I f bs ps xs p with
    | none => 1
    | some r => 1 + calls I f bs ps xs r n + calls I f bs ps (dropSet xs r) p n

theorem calls_exact (h : Lists T bs ps) (a : Ready T f.graph (members xs) (accepts p))
    (fuel : number I.vertices (both (members xs) (accepts p)) ≤ n) :
    calls I f bs ps xs p n + 1 = 2 * (peelRun I f bs ps xs p n).length := by
  induction n generalizing xs p with
  | zero =>
    obtain ⟨x,y,e⟩ := a.exit
    have lt : number I.vertices (fun _ => False) < number I.vertices (both (members xs) (accepts p)) :=
      number_strict _ (fun _ h => False.elim h) (I.complete x) ⟨e.1.1,e.1.2.2.1⟩ id
    omega
  | succ n ih =>
    rw [calls,peelRun]
    cases eq : pick I f bs ps xs p with
    | none =>
      cases found : xs.find? p with
      | none =>
        obtain ⟨x,y,e⟩ := a.exit
        exact (List.find?_eq_none.mp found _ e.1.1 e.1.2.2.1).elim
      | some v => rfl
    | some r =>
      have k := pick_ok h eq
      obtain ⟨q,wq,dq,aq⟩ := k.proper
      have smaller : number I.vertices (both (members xs) (accepts r)) <
          number I.vertices (both (members xs) (accepts p)) :=
        number_strict _ (fun _ t => ⟨t.1,k.inside t.2⟩) (I.complete q) ⟨wq,dq⟩ (fun h => aq h.2)
      have fst := ih (k.subready a) (by omega)
      obtain ⟨i,j,ep⟩ := k.exit
      have shorter : number I.vertices (both (rest (members xs) (accepts r)) (accepts p)) <
          number I.vertices (both (members xs) (accepts p)) :=
        number_strict _ (fun _ t => ⟨t.1.1,t.2⟩) (I.complete i)
          ⟨ep.1.1,k.inside ep.1.2.2.1⟩ (fun t => t.1.2 ep.1.2.2.1)
      have more := ih (xs := dropSet xs r) (p := p) (by rw [dropSet_eq]; exact k.remaining a)
        (by rw [dropSet_eq]; omega)
      simp only [List.length_append]
      omega

theorem calls_bound (I : Instance V) (h : Lists T bs ps)
    (a : Ready T f.graph (members xs) (accepts p)) :
    calls I f bs ps xs p I.vertices.length + 1 ≤ 2 * I.vertices.length := by
  have fuel : number I.vertices (both (members xs) (accepts p)) ≤ I.vertices.length :=
    List.length_filter_le _ _
  rw [calls_exact h a fuel]
  exact Nat.mul_le_mul_left _ ((peelRun_ok h a fuel).length I)

end Wood

end Orienteering.Growth.Param
