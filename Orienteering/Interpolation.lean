import Orienteering.Integration

/-! Appendix C to Sections 3 and 9. Choose the whole trace first. Its
length is bounded independently of the target. Verify price and window
data only on actual entries in that trace. -/
namespace Orienteering
open DP

theorem DP.Bridge.append {V : Type} {s : Slot V} {c δ a b d : Rat}
    (h : Bridge s c δ a b) (k : Bridge s c δ b d) : Bridge s c δ a d := by
  induction h with
  | stop => exact k
  | decrease h _ ih => exact .decrease h (ih k)
  | jump e em gain cost _ ih => exact .jump e em gain cost (ih k)

namespace Prune

variable {V : Type} {T : Hierarchy V} {E G H : Graph V} {M F S X U K L : Region V}
    {v r x y : V} {I : Instance V} {s : Slot V} {lam δ : Rat}
    {xs : List (Region V × V)}

/-- Supply an actual candidate and the raw estimates, without assuming
that the walk satisfies the interpolated cost bound. -/
def Recorded (I : Instance V) (T : Hierarchy V) (E G : Graph V) (M X : Region V)
    (s : Slot V) (lam δ : Rat) (F : Region V) (v : V) :=
  ∀ S, Point T E G M F S v → ∃ e ∈ s.menu, rewardSet I F ≤ e.credit ∧
    ∃ w b, Data I T E G M F S X v lam δ w b e ∧
      2 * (w.original - w.gain) - w.saving + w.alpha +
        2 * b.groups + w.boundary + 2 * w.tolerance ≤ s.base

theorem Trace.bridge (trace : Trace (Charged T E G M) F K xs)
    (quota : s.target = rewardSet I X)
    (recorded : ∀ z ∈ xs, Recorded I T E G M X s lam δ z.1 z.2) :
    Bridge s (4 * lam) δ (rewardSet I K) (rewardSet I F) := by
  induction trace with
  | stop => exact .stop _
  | @del W Z v xs _ step _ ih =>
    obtain ⟨D,pt⟩ := step
    obtain ⟨e,em,gain,w,b,data,base⟩ := recorded _ (.head _) D pt
    have cost := deletion_charge pt data quota base
    exact (ih (fun z m => recorded z (.tail _ m))).append
      (.jump e em gain cost (.stop _))

/-- One edge exchange. The larger pruned solution may be strictly
smaller than the first tree on the trace. The last decrease is free. -/
theorem exchange_list (I : Instance V)
    (safe : Safe T r) (root : U r)
    (tree : Forest E U) (conn : Connected E U full) (blocks : Compatible T E U)
    (other : Connected H U full)
    (diff : ∀ ⦃i j⦄, U i → U j → H.edge i j → (plus E x y).edge i j)
    (small : Blocks T E U K) (ks : Stable T E K)
    (large : Blocks T H U L) (ls : Stable T H L)
    (strict : rewardSet I K < rewardSet I L) :
    ∃ M G xs, Sub M U ∧ Sub L M ∧
      (∀ ⦃i j⦄, M i → M j → G.edge i j → (plus E x y).edge i j) ∧
      Trace (Charged T E G M) M K xs ∧ xs.length ≤ I.vertices.length ∧
      ∀ (X : Region V) (s : Slot V) (lam δ : Rat), s.target = rewardSet I X →
        (∀ z ∈ xs, Recorded I T E G M X s lam δ z.1 z.2) →
        Bridge s (4 * lam) δ (rewardSet I K) (rewardSet I L) := by
  have nsub : ¬ Sub L K := fun h => Rat.not_le.mpr strict (rewardSet_mono I h)
  obtain ⟨M,G,mu,lm,edges,steps⟩ :=
    charged_edges I.vertices I.complete safe root tree conn blocks other diff small ks large ls nsub
  obtain ⟨xs,tr,bound⟩ := steps.finite I.vertices I.complete
  have card : number I.vertices M ≤ I.vertices.length := List.length_filter_le _ _
  refine ⟨M,G,xs,mu,lm,edges,tr,by omega,?_⟩
  intro X s lam δ quota record
  exact (tr.bridge quota record).append (.decrease (rewardSet_mono I lm) (.stop _))

theorem rule_list (I : Instance V) (safe : Safe T r) (root : U r)
    (tree : Forest E U) (conn : Connected E U full) (blocks : Compatible T E U)
    (small : Blocks T E U K) (ks : Stable T E K) (D : Region V)
    (large : Blocks (select T (fun A => A ≠ D)) E U L)
    (ls : Stable (select T (fun A => A ≠ D)) E L) :
    ∃ xs, Trace (Charged T E E L) L K xs ∧ xs.length ≤ I.vertices.length ∧
      ∀ (X : Region V) (s : Slot V) (lam δ : Rat), s.target = rewardSet I X →
        (∀ z ∈ xs, Recorded I T E E L X s lam δ z.1 z.2) →
        Bridge s (4 * lam) δ (rewardSet I K) (rewardSet I L) := by
  have steps := charged_rule I.vertices I.complete safe root tree conn blocks small ks D large ls
  obtain ⟨xs,tr,bound⟩ := steps.finite I.vertices I.complete
  have card : number I.vertices L ≤ I.vertices.length := List.length_filter_le _ _
  exact ⟨xs,tr,by omega,fun _ _ _ _ quota record => tr.bridge quota record⟩

/-- A sequence of changes of rules, real edges or path collections.
All upward steps are supported by traces, not by a universal quota oracle. -/
inductive Changes (I : Instance V) (s : Slot V) (lam δ : Rat) : Rat → Rat → Prop where
  | down {a b} : b ≤ a → Changes I s lam δ a b
  | up {T E G M F K X xs a b} :
      Trace (Charged T E G M) F K xs → s.target = rewardSet I X →
      (∀ z ∈ xs, Recorded I T E G M X s lam δ z.1 z.2) →
      rewardSet I K ≤ a → b ≤ rewardSet I F → Changes I s lam δ a b
  | join {a b c} : Changes I s lam δ a b → Changes I s lam δ b c → Changes I s lam δ a c

theorem Changes.bridge {a b : Rat} (changes : Changes I s lam δ a b) :
    Bridge s (4 * lam) δ a b := by
  induction changes with
  | down h => exact .decrease h (.stop _)
  | up tr q recd h k =>
    exact .decrease h ((tr.bridge q recd).append (.decrease k (.stop _)))
  | join _ _ first last => exact first.append last

theorem Changes.menu (changes : Changes I s lam δ s.before.credit s.after.credit)
    (pos : 0 ≤ lam) (left : s.before ∈ s.menu) (right : s.after ∈ s.menu)
    (low : s.before.cost ≤ s.base + 4 * lam * (s.before.credit - s.target))
    (high : s.after.cost ≤ s.base + 4 * lam * (s.after.credit - s.target)) :
    Menu (4 * lam) δ s :=
  ⟨left,right,low,high,by grind,changes.bridge⟩

end Prune
end Orienteering
