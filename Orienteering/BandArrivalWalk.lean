import Orienteering.BandArrivalTight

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

open Euler

theorem follow_sub {P : V → Prop} (a : P x)
    (keep : ∀ e ∈ es, P e.1 ∧ P e.2) (n : Nat) :
    (Euler.follow x es n).rest ⊆ es ∧ ∀ z ∈ (Euler.follow x es n).visits, P z := by
  induction n generalizing x es with
  | zero => exact ⟨fun _ m => m,fun _ m => False.elim (List.not_mem_nil m)⟩
  | succ n ih =>
    rw [Euler.follow]
    cases h : es.find? (Euler.incident x) with
    | none => exact ⟨fun _ m => m,fun _ m => False.elim (List.not_mem_nil m)⟩
    | some e =>
      have ends := keep e (List.mem_of_find?_eq_some h)
      have b : P (Euler.other x e) := by unfold Euler.other; split; exact ends.2; exact ends.1
      have p := ih (es:=es.erase e) b (fun f m => keep f (List.erase_subset m))
      have c := ih (es:=(Euler.follow (Euler.other x e) (es.erase e) n).rest) a
        (fun f m => keep f (List.erase_subset (p.1 m)))
      refine ⟨fun _ m => List.erase_subset (p.1 (c.1 m)),?_⟩
      intro z m
      rcases List.mem_append.mp m with left|right
      · exact c.2 z left
      rcases List.mem_cons.mp right with rfl|right
      · exact a
      rcases List.mem_cons.mp right with rfl|right
      · exact b
      exact p.2 z right

theorem walk_sub {P : V → Prop} (a : P x)
    (keep : ∀ e ∈ es, P e.1 ∧ P e.2) (y : V) :
    ∀ z ∈ Euler.walk x y es, P z :=
  fun z m => (follow_sub a keep es.length).2 z ((tidy_sublist x y _).subset m)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
