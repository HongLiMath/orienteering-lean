import Orienteering.BatchClaim

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Batch
variable {p : Nat} {D : Rat} {jobs : List (Group V)} {j k : Group V}
  {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}


def solveGroup (I : Instance V) (A : V → Bool) (lam D : Rat) (n p : Nat) (j : Group V) :=
  Zone.route I A lam D j.zone j.qs n p

def applies (jobs : List (Group V)) (walks : Group V → List (V × V)) (n : Nat) :=
  ∀ j ∈ jobs, Routes n j.qs (walks j) ∧ j.zone.Legal (walks j)

def good (jobs : List (Group V)) (sol : Group V → List (Trip V)) :=
  ∀ j ∈ jobs, Paired j.qs (sol j) ∧ j.zone.Legal (arcs (sol j))

def error (fs : List (Frame V)) (p : Nat) := total Block.weight (increments fs) / (p : Rat)

def missed (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (walks : Group V → List (V × V)) :=
  total (loss I jobs walks) (increments fs)

theorem solve_spec (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (sep : Disjoint jobs)
    (comp : applies jobs walks n) :
    let fs := (run I A lam).periods
    let sol := solveGroup I A lam D n p
    good jobs sol ∧
    total (metric I) (allArcs jobs sol) - 2*total Block.weight (claimed I fs jobs sol) ≤
      objective (metric I) (increments fs) 1 (jobs.flatMap walks) +
      missed I fs jobs walks + error fs p := by
  let fs := (run I A lam).periods
  let sol := solveGroup I A lam D n p
  constructor
  · intro j m
    obtain ⟨r,k⟩ := comp j m
    obtain ⟨pair,legal,_⟩ := Zone.route_spec I fixed pos bound pp r k
    exact ⟨pair,legal⟩
  have sum : total (fun j => total (metric I) (arcs (sol j)) -
      rebate (table I fs j) (sol j)) jobs ≤
    total (fun j => objective (metric I) (table I fs j) 1 (walks j) +
      total Block.weight (table I fs j)/(p : Rat)) jobs := by
    apply Prune.Path.compare_sum
    intro j m
    obtain ⟨r,k⟩ := comp j m
    exact (Zone.route_spec I fixed pos bound pp r k).2.2.1
  rw [Prune.sum_sub,claim_sum I fs sep,← h_sum,Prune.Path.add_sum] at sum
  have main := compare_total I fs jobs walks
  have err := batch_error I fs sep p pp
  change total (metric I) (allArcs jobs sol) - 2*total Block.weight (claimed I fs jobs sol) ≤
      objective (metric I) (increments fs) 1 (jobs.flatMap walks) +
      missed I fs jobs walks + error fs p
  unfold missed error
  grind

theorem solve_slack (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (sep : Disjoint jobs)
    (comp : applies jobs walks n)
    {rows : V → List (Prune.Atom V)}
    (ledger : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    {l r : V} {xs : List V} {left : List (V × V)}
    (part : (jobs.flatMap walks ++ left).Perm es) (sub : es.Sublist (Prune.Path.steps l r xs)) :
    let fs := (run I A lam).periods
    let sol := solveGroup I A lam D n p
    good jobs sol ∧
    total (metric I) (allArcs jobs sol) - 2*total Block.weight (claimed I fs jobs sol) ≤
      Prune.Path.slack I.d (I.vertices.flatMap rows) l r xs +
      missed I fs jobs walks + error fs p := by
  obtain ⟨g,k⟩ := solve_spec I fixed pos bound pp sep comp
  have h := (record I A pos).1
  have rp (e : V × V) : 0 ≤ residual (metric I) (increments (run I A lam).periods) e := by
    obtain ⟨u,v⟩ := e
    unfold residual metric
    rw [incremental_price h]
    have := h.feasible u v
    dsimp only; grind
  have z := path_objective (.refl _) part rp
  have le := Rat.le_trans z (interior_slack h ledger sub)
  exact ⟨g,by grind⟩


end Batch

end Orienteering.Discount
