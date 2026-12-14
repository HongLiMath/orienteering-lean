import Orienteering.BandRebateCross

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
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Rebate
open Classical
noncomputable section
variable {D : Prune.Region V} {d : List V × V}

theorem edit_detail (J : Instance V) (m : (F,G) ∈ edits ds z es u vs) :
    ∃ pre v tail, vs = pre ++ v::tail ∧
    total (metric J) F = total (metric J) (es ++ (u,z)::ds) + excess J u z pre ∧
    ∀ w, onPath F w ↔ onPath (es ++ (u,z)::ds) w ∨ w ∈ pre := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons a vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨[],a,vs,rfl,?_,by simp⟩
      rw [excess,length]
      grind
    obtain ⟨pre,v,tail,e,cost,vis⟩ := ih h
    have eq : es ++ [(u,a)] ++ (a,z)::ds = es ++ (u,a)::(a,z)::ds := by simp
    rw [eq] at cost vis
    refine ⟨a::pre,v,tail,by rw [e,List.cons_append],?_,?_⟩
    · simp only [cost,total_append,total,metric,excess,length]
      grind
    intro w
    have step := (splice J (fun _ => false) es ds u a z).pins w
    simp only [Bool.false_eq_true,false_or] at step
    rw [vis,step,List.mem_cons,or_assoc]

theorem loop_detail (J : Instance V) (m : (F,G) ∈ loop H u front) :
    ∃ pre v tail, front = pre ++ v::tail ∧
    total (metric J) F = total (metric J) H + detour J u pre ∧
    ∀ w, w = u ∨ onPath F w ↔ (w = u ∨ onPath H w) ∨ w ∈ pre := by
  cases front with
  | nil => contradiction
  | cons a vs =>
    rw [loop,List.mem_cons] at m
    rcases m with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨[],a,vs,rfl,by simp [detour,Rat.add_zero],by simp⟩
    obtain ⟨pre,v,tail,e,cost,vis⟩ := edit_detail J h
    refine ⟨a::pre,v,tail,by rw [e,List.cons_append],?_,?_⟩
    · simp only [cost,total_append,total,metric,excess,detour]
      grind
    intro w
    rw [vis,List.mem_cons]
    have ext : onPath (H ++ [(u,a)] ++ [(u,a)]) w ↔ onPath H w ∨ w = u ∨ w = a := by
      simp [onPath]
      grind
    rw [ext]
    grind

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
