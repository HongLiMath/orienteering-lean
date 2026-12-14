import Orienteering.WindowValid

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


variable {rows : V → List (Prune.Atom V)} {h : Choice V}

def threshold (points : List V) (B : Nat) := points.length * points.length + 2*B

def overhead (I : Instance V) (Z points : List V) (B p : Nat) (t D : Rat)
    (links : List (V × V)) :=
  2*(((Z.length + threshold points B : Nat) : Rat)*t) +
  (I.vertices.length : Rat)*D/(p : Rat) + total (metric I) links

theorem ring_gain (ok : ValidRings I A lam t g k (2*rad) base rings)
    (pos : 0 ≤ lam) (jobs : List (Group V)) (links : List (V × V)) :
    (rings.length : Rat)*(2*g - 2*k - 4*rad) ≤
      Choice.saving I (viaRings (run I A lam).periods jobs links rings) +
      total (metric I) (baseline jobs links) := by
  have le := ok.saving pos
  unfold Choice.saving
  rw [ring_steps,total_append]
  simp only [Choice.refund,viaRings]
  grind

/-- Both kinds of prescribed paths are generated at every multiplier.
Only the proof distinguishes the number of excluded large blocks. -/
theorem options_spec (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (sep : Disjoint jobs)
    (comp : applies jobs walks n) (part : Contained (jobs.flatMap walks) es)
    (ledger : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (tp : 0 ≤ t) (gp : 0 < g)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (margin : Margin I jobs walks Z (2*g)) (term : Terminals A jobs links Z)
    (marked : Marked jobs walks base) (sites : Sites I A base g t k rad points) (B : Nat) :
    ∃ h ∈ options I A base lam D g n p B jobs links,
      Correct A (run I A lam).periods Z jobs links h ∧
      (total (metric I) h.steps - h.refund ≤
          Prune.Path.inside I.d (I.vertices.flatMap rows) es + overhead I Z points B p t D links ∨
        (B : Rat)*(2*g - 2*k - 4*rad) ≤ h.saving I + total (metric I) (baseline jobs links)) := by
  let fs := (run I A lam).periods
  obtain ⟨ok,many | cost⟩ :=
    grouped I fixed pos bound pp sep comp part ledger tp merged margin (threshold points B)
  · obtain ⟨rs,m,len,v,off⟩ := from_many (n := B) fixed pos tp gp sites merged marked many
    have gain := ring_gain v pos jobs links
    rw [len] at gain
    exact ⟨viaRings fs jobs links rs,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,m,rfl⟩),
      valid_rings term v off,.inr gain⟩
  let sol := solveGroup I A lam D n p
  refine ⟨viaFlow I fs jobs links sol,List.mem_cons_self,valid_flow I fs term ok,.inl ?_⟩
  rw [flow_steps,total_append]
  simp only [Choice.refund,viaFlow,overhead,fs,sol]
  grind

theorem force_length (I : Instance V)
    (req : ∀ v, total (divergence v) ds = total (divergence v) (requests l r zs))
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (spread : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2) :
    2*(I.d a r - I.d a l) + Transport.span I zs ≤ 2*total (metric I) ds := by
  have bal : Transport.Balance l r zs (asFlow ds) := by
    intro v
    rw [as_net,req,request_net]
  have hp : ∀ e ∈ asFlow ds, 0 ≤ e.amount := by
    intro e m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact show (0 : Rat) ≤ 1 by decide
  rw [← volume_eq]
  exact (Transport.reversal I a R sizes spread dev hp bal).2


end Window

end Orienteering.Discount
