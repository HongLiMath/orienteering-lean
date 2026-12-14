import Orienteering.GapReach
import Orienteering.CompletionWalk

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}

variable {allowed : V × V → Bool} {β W : Rat} {L R : Slot V → Rat} {G : Prune.Graph V}


/-- Only the second copy of real edges is expanded. The unmodified
first copy together with H retains all required vertices. -/
theorem gaps (s : Spans G xs (H ++ es)) (root : x ∈ xs)
    (bounds : ∀ g ∈ gs, g.l ∈ xs ∧ g.r ∈ xs)
    (layout : Pattern p x y gs H W)
    (realized : ∀ e ∈ es, Realizable I allowed n e)
    (geo : ∀ ds, (∀ a ∈ ds, allowed a) → Geometry I H ds p β L R gs) :
    xs ⊆ route x y (walk I allowed n x y H es gs) ∧
    length I x y (walk I allowed n x y H es gs) + (p y - p x) ≤
      2*total (metric I) es + total (metric I) H + W + total L gs + total R gs := by
  obtain ⟨legal,price⟩ := expand_valid realized
  have reach (g : Slot V) (m : g ∈ gs) : Link I (H ++ expand I allowed n es) g.l g.r :=
    expanded I allowed n (s.link I (bounds g m).1 (bounds g m).2)
  obtain ⟨shift,save⟩ := saving (geo _ legal) reach
  have par : Parity x y (corrected I allowed n H es gs) :=
    repair_parity shift layout.parity (expand_net I allowed n es)
  have support : H ++ es ⊆ corrected I allowed n H es gs :=
    fun _ m => List.mem_append.mpr (.inl m)
  obtain ⟨cover,le⟩ := Euler.walk_spec I par s.whole root
    (fun u a v b e => (s.edges u a v b e).imp (fun m => support m) (fun m => support m))
  refine ⟨cover,?_⟩
  have eq := layout.telescope L R
  unfold walk
  rw [corrected,total_append,total_append] at le
  unfold corrected
  grind

variable {A : V → Bool} {fs : List (Frame V)} {s : Growth.State V} {lam : Rat}
  {h : History I A lam fs s}

theorem forest_spans (pr : Pruned h H xs) (span : ∀ v, s.rep v = s.rep x) :
    Spans (Completion.finish I H fs).graph xs (H ++ Completion.real I H fs xs) :=
  ⟨pr.connected span,fun _ l _ r e => Window.all_edges l r e⟩

def routeFor (I : Instance V) (A : V → Bool) (lam : Rat) (allowed : V × V → Bool)
    (n : Nat) (x y : V) (c : Window.Choice V) (gs : List (Slot V)) :=
  walk I allowed n x y c.steps (Window.forest I A lam c) gs

theorem completion (pos : 0 ≤ lam) (fixed : A x = true)
    (pins : ∀ g ∈ gs, A g.l ∧ A g.r) (c : Window.Choice V)
    (layout : Pattern p x y gs c.steps W)
    (realized : ∀ e ∈ Window.forest I A lam c, Realizable I allowed n e)
    (geo : ∀ ds, (∀ a ∈ ds, allowed a) → Geometry I c.steps ds p β L R gs) :
    let path := routeFor I A lam allowed n x y c gs
    Window.survivors I A lam c ⊆ route x y path ∧
      length I x y path + (p y - p x) ≤ Window.combined I A lam c +
        W + total L gs + total R gs := by
  have pr := pruned (record I A pos).1 c.steps
  have span := forest_spans pr (Growth.connected I pos fixed)
  exact gaps span (pr.fixed fixed)
    (fun g m => ⟨pr.fixed (pins g m).1,pr.fixed (pins g m).2⟩) layout realized geo


end Gap

end Orienteering.Discount
