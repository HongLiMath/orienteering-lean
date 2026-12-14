import Orienteering.CompletionBudget
import Orienteering.EulerWalk

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Window
open Batch Reserve
variable {jobs : List (Group V)} {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}
  {links zs : List (V × V)} {a l r u : V} {t g k rad D : Rat} {p B : Nat}
  {Z points : List V} {base : V → Bool} {rings : List (Ring V)}

open Growth.Completion
variable {rows : V → List (Prune.Atom V)} {h : Choice V}


def copies (I : Instance V) (A : V → Bool) (lam : Rat) (h : Choice V) :=
  h.steps ++ forest I A lam h ++ forest I A lam h

def routeFor (I : Instance V) (A : V → Bool) (lam : Rat) (x y : V) (h : Choice V) :=
  Euler.walk x y (copies I A lam h)

theorem all_edges {xs : List V} {u v : V} (l : u ∈ xs) (r : v ∈ xs)
    (edge : (Completion.finish I es fs).graph.edge u v) :
    (u,v) ∈ es ++ Completion.real I es fs xs ∨ (v,u) ∈ es ++ Completion.real I es fs xs := by
  by_cases paid : (seed I es).name u = (seed I es).name v
  · rcases initial_edge (skipped paid edge) with a | a
    · exact .inl (List.mem_append.mpr (.inl a))
    exact .inr (List.mem_append.mpr (.inl a))
  rcases edge with e | e
  · exact .inl (List.mem_append.mpr (.inr (real_iff.mpr ⟨e,l,r,paid⟩)))
  exact .inr (List.mem_append.mpr (.inr (real_iff.mpr ⟨e,r,l,Ne.symm paid⟩)))

theorem copies_cost (I : Instance V) (A : V → Bool) (lam : Rat) (h : Choice V) :
    total (metric I) (copies I A lam h) = combined I A lam h := by
  rw [copies,total_append,total_append,combined]
  change _ + Growth.cost I _ + Growth.cost I _ = _
  grind

theorem walk_bound (I : Instance V) (pos : 0 ≤ lam) (fixed : A x = true)
    (par : Euler.Parity x y h.steps) :
    survivors I A lam h ⊆ route x y (routeFor I A lam x y h) ∧
    length I x y (routeFor I A lam x y h) ≤ combined I A lam h := by
  have p := pruned (record I A pos).1 h.steps
  have whole := p.connected (Growth.connected I pos fixed)
  rw [← copies_cost]
  apply Euler.walk_spec I (Euler.double par _) whole (p.fixed fixed)
  intro u l v r e
  rcases all_edges l r e with a | a
  · exact .inl (List.mem_append.mpr (.inl a))
  exact .inr (List.mem_append.mpr (.inl a))

theorem route_size (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) (h : Choice V) (x y : V) :
    let m := 3*h.steps.length + 6*I.vertices.length
    (routeFor I A lam x y h).length ≤ 2*m ∧
      (Euler.follow x (copies I A lam h) (copies I A lam h).length).calls ≤ 2*m+1 := by
  have len : (forest I A lam h).length ≤ h.steps.length + 3*I.vertices.length :=
    Nat.le_trans (real_bound ..) (Nat.add_le_add_left (length_bound I A pos) _)
  have edge : (copies I A lam h).length ≤ 3*h.steps.length + 6*I.vertices.length := by
    rw [copies,List.length_append,List.length_append]
    omega
  obtain ⟨a,b⟩ := Euler.walk_size x y (copies I A lam h)
  unfold routeFor
  dsimp only
  omega


/-- A whole window whose odd vertices are the endpoints of the interval.
The reward on the right is the credit of the surviving set. -/
theorem window_route (I : Instance V) (y : V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (sep : Disjoint jobs)
    (comp : applies jobs walks n) (part : Contained (jobs.flatMap walks) es)
    (ledger : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (tp : 0 ≤ t) (gp : 0 < g)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (margin : Margin I jobs walks Z (2*g)) (term : Terminals A jobs links Z)
    (marked : Marked jobs walks base) (sites : Sites I A base g t k rad points)
    (req : ∀ v, total (divergence v) (baseline jobs links) =
      total (divergence v) (requests x y zs))
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (spread : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2)
    (enough : 2*total (metric I) (baseline jobs links) ≤ (B : Rat)*(2*g - 2*k - 4*rad))
    (pinned : ∀ e ∈ links, e.1 ∈ Z)
    (vs : List V) (incl : ∀ z, A z = true → z ∈ route x y vs) :
    ∃ h ∈ options I A base lam D g n p B jobs links,
      Correct A (run I A lam).periods Z jobs links h ∧
      value I (survivors I A lam h) ≤ reward I x y (routeFor I A lam x y h) ∧
      2*length I x y (routeFor I A lam x y h) + 2*(I.d a y - I.d a x) + Transport.span I zs ≤
        4*length I x y vs + 8*lam*(value I (survivors I A lam h) - reward I x y vs) -
        4*Prune.Path.slack I.d (I.vertices.flatMap rows) x y vs +
        4*(Prune.Path.inside I.d (I.vertices.flatMap rows) es + overhead I Z points B p t D links) := by
  obtain ⟨h,m,c,le⟩ := combined_bound I fixed pos bound pp sep comp part ledger tp gp merged
    margin term marked sites req sizes spread dev enough pinned y vs incl
  have par : Euler.Parity x y h.steps :=
    Euler.transfer (Euler.base x y zs) (fun v => (c.balance v).trans (req v))
  obtain ⟨sub,upper⟩ := walk_bound I pos fixed par
  exact ⟨h,m,c,value_mono I (fun _ m => sub m),by grind⟩

end Window

end Orienteering.Discount
