import Orienteering.SeriesQuotaFlow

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

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

variable {cash : Rat}

variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)


def Layout.units (d : Layout V) := (d.groups.flatMap Group.qs).length

omit [DecidableEq V] in
theorem Layout.length_edges (sol : Group V → List (Trip V)) (d : Layout V) :
    (d.edges sol).length = (Batch.allArcs d.groups sol).length + d.transitions.length := by
  induction d with
  | stop => rfl
  | gap _ _ ih => exact ih
  | win _ jobs links devs _ d ih =>
    simp only [Layout.edges,Layout.transitions,Layout.groups,Batch.allArcs,
      Batch.unionPaths,arcs,List.flatMap_append,List.length_append] at *
    omega

theorem flow_size (I : Instance V) (pairs : ∀ j ∈ jobs, Paired j.qs (sol j)) :
    (Batch.unionPaths jobs sol).length = (jobs.flatMap Group.qs).length ∧
    (Batch.allArcs jobs sol).length ≤ (jobs.flatMap Group.qs).length * I.vertices.length := by
  have eq : (Batch.unionPaths jobs sol).length = (jobs.flatMap Group.qs).length := by
    induction jobs with
    | nil => rfl
    | cons j jobs ih =>
      have k : (sol j).length = j.qs.length := by
        simpa using congrArg List.length (pairs j (.head _)).froms
      simp only [Batch.unionPaths,List.flatMap_cons,List.length_append,k,
        show (jobs.flatMap sol).length = _ from ih (fun u m => pairs u (.tail _ m))]
  refine ⟨eq,?_⟩
  rw [← eq]
  apply flat_bound
  intro t m
  obtain ⟨j,mj,mt⟩ := List.mem_flatMap.mp m
  have nd := (List.nodup_cons.mp ((pairs j mj).paths t mt).2).2
  have a := nodup_length nd (ys := I.vertices) (fun x _ => I.complete x)
  simpa only [List.length_map] using a

def count (N Q J T m : Nat) :=
  (2*(Q*N) + 2*Q + J) * cap N + tableBound N (Q*N + T) m

theorem table_mono {h k : Nat} (le : h ≤ k) (N m : Nat) :
    tableBound N h m ≤ tableBound N k m := by
  have a := Nat.mul_le_mul_right N (Nat.add_le_add_right le (6*N))
  have b := Nat.mul_le_mul_left ((3*N+1)*N) (Nat.mul_le_mul_left m a)
  unfold tableBound Mix.bound Mix.countBound
  omega

include c in
theorem Data.sizes :
    let N := I.vertices.length
    let Q := d₀.units
    let J := d₀.groups.length
    let T := d₀.transitions.length
    let H := runPaths I A l limit n p₀ d₀
    let H' := runPaths I A r limit n p₀ d₀
    let ms := runChanges I A b.x l r limit n p₀ d₀
    H.length ≤ Q*N + T ∧ H'.length ≤ Q*N + T ∧ ms.length ≤ 2*(Q*N) + 2*Q + J := by
  have ends (j) (m : j ∈ d₀.groups) :=
    under_both (walks := walks) (j₀ := j) c.grid c.pp (c.comp j m).1 (c.comp j m).2
  let sol := Batch.solveGroup I A l limit n p₀
  let alt := Batch.solveGroup I A r limit n p₀
  obtain ⟨u,v⟩ := flow_size I (jobs := d₀.groups) (sol := sol) (fun j m => (ends j m).1.1)
  obtain ⟨a,b⟩ := flow_size I (jobs := d₀.groups) (sol := alt) (fun j m => (ends j m).2.1)
  simp only [runPaths,runChanges,Layout.units,Layout.length_edges,Layout.changes_size]
  unfold sol alt at *
  omega

include c in
theorem Data.count :
    (candidates I A b l r η limit m n p₀ d₀).length ≤
      Series.count I.vertices.length d₀.units d₀.groups.length d₀.transitions.length m := by
  obtain ⟨_,a,b⟩ := c.sizes
  exact Nat.le_trans (flow_quota c).1
    (Nat.add_le_add (Nat.mul_le_mul_right _ b) (table_mono a _ _))


end Series

end Restricted

end Orienteering.Growth.Completion
