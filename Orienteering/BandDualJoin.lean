import Orienteering.BandDualPair

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

/-- A concrete default for every row. Each mark is attached only
when its component has not been seen in the suffix. -/
def joinCost (J : Instance V) (H : Pairs V) (x : V) : List V → Rat
  | [] => 0
  | v::vs =>
    let w := seed J H
    let seen := (vs ++ [x]).any (fun y => decide (w.name v = w.name y))
    joinCost J H x vs + if seen then 0 else J.d v x

def marks (J : Instance V) (A : V → Bool) (x : V) := (J.vertices.filter A) ++ [x]

theorem mark_cover (J : Instance V) (H : Pairs V) (A : V → Bool) (x : V) :
    Covers J A H (marks J A x) := by
  intro v m
  exact ⟨v,List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨J.complete v,m⟩)),m,rfl⟩

theorem join_all (J : Instance V) (H : Pairs V) (pin : A x)
    (ok : ∀ v ∈ vs, A v) :
    ∃ φ, Pivot.Links J A H (vs ++ [x]) φ (joinCost J H x vs) := by
  induction vs with
  | nil => exact ⟨_,.start x pin⟩
  | cons v vs ih =>
    have ⟨pv,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨φ,t⟩ := ih tail
    rw [joinCost,List.cons_append]
    split
    · rename_i h
      obtain ⟨y,mem,same⟩ := List.any_eq_true.mp h
      have u := Pivot.Links.add (u:=v) t mem (of_decide_eq_true same) pv
      rw [Pivot.link,if_pos pv,J.diag] at u
      exact ⟨_,u⟩
    have u := Pivot.Links.add (u:=x) t (List.mem_append.mpr (.inr (.head _))) rfl pv
    rw [Pivot.link,if_pos pin] at u
    exact ⟨_,u⟩

theorem mark_links (J : Instance V) (H : Pairs V) (pin : A x) :
    ∃ φ, Pivot.Links J A H (marks J A x) φ (joinCost J H x (J.vertices.filter A)) :=
  join_all J H pin (fun _ m => (List.mem_filter.mp m).2)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
