import Orienteering.CarveDescentFlow

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

open Growth.Completion.Restricted.Series.Landmarks Prune.Path DP Growth
variable [DecidableEq V] {q d E extra : Nat} {s : Scales (extra+3) (variationFactor q) E}

def Routed (I : Instance V) (a y : V) (xs : List V) (q : Nat) (R : Rat) :=
  let n := I.vertices.length
  ∃ rs, Pieces a y rs (steps a y xs) ∧ (requests a y rs).length ≤ 2*n+1 ∧
    ∀ (A : V → Bool) (lam U : Rat) (k : Nat), A a = true → 0 ≤ lam →
      (∀ w, I.d a w ≤ U) → 0 < k →
      let qs := requests a y rs
      let ts := paths I A lam qs n k
      let bs := eligible (Growth.run I A lam).periods qs
      Paired qs ts ∧
      3*I.d a y + ((q:Rat)-3)*R < 3*total (metric I) (arcs ts) ∧
      total (metric I) (arcs ts) - rebate bs ts ≤
        objective (metric I) bs 1 (steps a y xs) + (n:Rat)*U/(k:Rat) ∧
      (arcs ts).length ≤ iterations qs n k * (qs.length * (n+1)) + 3*n*n*n

theorem steps_le (I : Instance V) (nd : (route a y xs).Nodup) :
    (steps a y xs).length ≤ I.vertices.length := by
  have size : (steps a y xs).length = xs.length+1 := by
    induction xs generalizing a with
    | nil => rfl
    | cons z xs ih =>
      rw [steps,List.length_cons,ih (List.nodup_cons.mp nd).2,List.length_cons]
  have le := nodup_bound _ _ nd (fun {v} _ => I.complete v)
  simp only [route,List.length_append,List.length_cons] at le
  omega

theorem Distant.routed (far : Distant I a q d R (route a y xs))
    (nd : (route a y xs).Nodup) (radius : Grid.Maximum I a (Grid.pairs (route a y xs)) R) :
    Routed I a y xs q R := by
  have le := steps_le I nd
  obtain ⟨rs,p,count,low⟩ := far.requests_large (Grid.Maximum.guessed I radius).2 radius.bound
  refine ⟨rs,p,by omega,?_⟩
  intro A lam U k fixed pos bound acc qs ts bs
  obtain ⟨pair,price,num⟩ := route_guarantee p le fixed pos bound acc
  refine ⟨pair,?_,price,num⟩
  have key : I.d a y - I.d a a + 2*Transport.reverseGain I a rs ≤ total (metric I) (arcs ts) :=
    paired_drop I a pair
  rw [I.diag] at key
  grind

theorem records_or_routed (s : Scales (extra+3) (variationFactor q) E)
    (ep : 16777216 ≤ E) (nd : (route a y xs).Nodup)
    (radius : Grid.Maximum I a (Grid.pairs (route a y xs)) R) :
    AtPath I (networks I (settingFor q s.fineDepth)) a y xs R ∨
    AtPath I (s.network I) a y xs R ∨
    (AllLight I a R q s.fineDepth (route a y xs) ∧
      Distant I a q s.fineDepth R (route a y xs) ∧ Routed I a y xs q R) := by
  rcases s.records_or_distant ep nd radius with h|h|⟨l,f⟩
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr ⟨l,f,f.routed nd radius⟩)

end Orienteering.Discount.Carve.Scales
