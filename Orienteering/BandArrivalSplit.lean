import Orienteering.BandArrivalTail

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
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {T : List V} {gs : List (Frame V)}

theorem split_edit (J : Instance V) (A : V → Bool)
    (m : (F,W) ∈ edits ds z es u vs) :
    ∃ pre v tail i, vs = pre ++ v::tail ∧ Insert J A F W i v ∧
    total (metric J) F = total (metric J) (es ++ (u,z)::ds) + excess J u z pre ∧
    ∀ w, onPath (es ++ (u,z)::ds) w ∨ w ∈ pre → onPath F w := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons a vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨[],a,vs,u,rfl,splice J A es ds u a z,?_,by simp⟩
      rw [excess,length]
      grind
    obtain ⟨pre,v,tail,i,e,ins,cost,vis⟩ := ih h
    have eq : es ++ [(u,a)] ++ (a,z)::ds = es ++ (u,a)::(a,z)::ds := by simp
    rw [eq] at cost vis
    refine ⟨a::pre,v,tail,i,by rw [e,List.cons_append],ins,?_,?_⟩
    · simp only [cost,total_append,total,metric,excess,length]
      grind
    intro w t
    apply vis
    have step := (splice J (fun _ => false) es ds u a z).pins w
    simp only [Bool.false_eq_true,false_or] at step
    rwa [step,or_assoc,← List.mem_cons]

theorem split_loop (J : Instance V) (pin : A u) (m : (F,W) ∈ loop H u vs) :
    ∃ pre v tail i, vs = pre ++ v::tail ∧ Insert J A F W i v ∧
    total (metric J) F = total (metric J) H + detour J u pre ∧
    pre ⊆ pins J A F := by
  cases vs with
  | nil => contradiction
  | cons a vs =>
    rw [loop,List.mem_cons] at m
    rcases m with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨[],a,vs,u,rfl,extend_insert J (.inl pin) a,by simp [detour,Rat.add_zero],List.nil_subset _⟩
    obtain ⟨pre,v,tail,i,e,ins,cost,vis⟩ := split_edit J A h
    refine ⟨a::pre,v,tail,i,by rw [e,List.cons_append],ins,?_,?_⟩
    · simp only [cost,total_append,total,metric,excess,detour]
      grind
    intro w hw
    apply (has ..).mpr
    right
    apply vis
    rcases List.mem_cons.mp hw with eq|m
    · exact .inl ⟨_,List.mem_append.mpr (.inr (.head _)),.inr eq⟩
    exact .inr m

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
