import Orienteering.MixStep

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

variable {τ W β : Rat} {zs ys rs : List V} {us : V → List (Atom V)}
  {L R : Discount.Gap.Slot V → Rat} {slot : DP.Slot V} {o : Plan V} {n : Nat}
  {g : Wood V} {anchors : List V} {Y : Region V}

variable (a₀ : Setup I A o l r η limit τ m js us anchors zs Y (members rs) β W L R)


/-- For each edge of the target, run a single exchange and list the
intermediate prunings only if the reward increases. -/
def series (I : Instance V) (A : V → Bool) (o : Plan V) (l r : Rat) (rs : List V)
    (b f : Wood V) : Pairs V → List (Arc V)
  | [] => []
  | (i,j)::es =>
    let w := Wood.insert I f b i j
    oneStep I A o l r rs f w i j ++ series I A o l r rs b w es

theorem series_size (I : Instance V) (A : V → Bool) (o : Plan V) (l r : Rat)
    (rs : List V) (b f : Wood V) (es : Pairs V) :
    (series I A o l r rs b f es).length ≤ es.length * I.vertices.length := by
  induction es generalizing f with
  | nil => simp [series]
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    rw [series,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add (ih _) (step_size ..)

omit [DecidableEq V] in
theorem extend_path (p : Wood.Between a b f) (mv : Wood.Move f w b i j) (e : b.graph.edge i j) :
    Wood.Between a b w := by
  refine ⟨mv.tree,Nat.le_trans mv.size p.size,?_,
    fun _ _ x y => mv.retain (p.common x y) y,fun _ c d => mv.keep (p.block c d) d⟩
  intro u v edge
  rcases mv.only edge with uv | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact p.origin uv
  · exact .inr e
  exact .inr (b.graph.symm e)

def atTime (I : Instance V) (A : V → Bool) (o : Plan V) (l r η : Rat) (k : Nat) :=
  spliceTree I A o.H l r ((k : Rat)*η)

include a₀ in
theorem Setup.path (p : Window I A o.H l r η k f) (mk : k ≤ m)
    (size : f.links.length ≤ n)
    (dest : ∀ e ∈ es, (atTime I A o l r η k).graph.edge e.1 e.2)
    (missing : ∀ e ∈ (atTime I A o l r η k).links, f.graph.edge e.1 e.2 ∨ e ∈ es)
    (target : slot.target = reward I o.x o.y zs)
    (base : slot.base = 2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)))
    (items : series I A o l r rs (atTime I A o l r η k) f es ⊆ slot.menu) :
    Bridge slot (4*l) (budget I A o l η τ us anchors zs W L R (n+1))
      (score I A o l r rs f) (score I A o l r rs (atTime I A o l r η k)) := by
  have goal : (atTime I A o l r η k).Tree := spanning o.H a₀.grid.fixed a₀.grid.sides.2.2 l _
  induction es generalizing f with
  | nil =>
    have path := Wood.visit_path I p.tree goal [] dest missing
    cases path with
    | finish _ eq =>
      unfold score
      rw [Wood.local_agree I (a₀.grid.rules p).2 (a₀.grid.safe p a₀.grid.fixed)
        a₀.root (a₀.connected p) eq]
      exact .stop _
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have edge := dest (i,j) (.head _)
    have mv := Wood.insert_move p.tree goal I edge
    have next : Window I A o.H l r η k (Wood.insert I f (atTime I A o l r η k) i j) :=
      extend_path p mv edge
    rw [series] at items
    have first := a₀.one p next mk mv size target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    exact first.append (ih next (Nat.le_trans mv.size size) (fun e m => dest e (.tail _ m))
      (Wood.next_missing mv missing) (fun _ m => items (List.mem_append.mpr (.inr m))))


end Mix

end Orienteering.Growth.Completion
