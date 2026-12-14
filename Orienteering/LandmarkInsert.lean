import Orienteering.LandmarkLines
import Orienteering.SeriesComponent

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


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

omit [DecidableEq V] in
theorem loosen {c : Column V} {ls : List Rat} {hi : Rat}
    (coh : Coherent ls hi 0 c) (nn : 0 ≤ ε) : Coherent ls hi ε c := by
  refine ⟨fun l r pair => ?_,coh.2⟩
  have q := coh.1 l r pair
  exact ⟨q.left,q.right,q.low,q.high,q.nonneg,
    raise_price q.bridge (fun _ a => a) rfl (by grind)⟩

theorem Funded.component
    (fund : Funded J₀ task zs book.tasks book.limit book.mesh ρ book.times h₀)
    (mesh : Mesh J₀ task book.tasks book.limit book.mesh book.times)
    (sizes : Counts J₀ task h₀)
    (submitAll : ∀ e ∈ task.all J₀ book.tasks book.limit book.mesh book.times,
      submit i₀ i₁ y restore e ∈ book.all)
    (loc : Located J₀ task.plan I a z' y restore book.ports i₀ i₁)
    (nn : 0 ≤ ε)
    (eq : reward J₀ task.plan.x task.plan.y zs = reward I ((book.states I a z').vertex i₀) y o)
    (le : length J₀ task.plan.x task.plan.y zs ≤ length I ((book.states I a z').vertex i₀) y o)
    (saved : allowance J₀.vertices.length h₀ task.diam book.mesh ρ + save ≤
      shiftCost J₀ task.plan I a ((book.states I a z').vertex i₀) y) :
    let B := book.states I a z'
    Component I a z' book ε i₀ i₁ (reward I (B.vertex i₀) y o) (referenceAt I a y B i₀ i₁ o) 0 save := by
  obtain ⟨pick,h⟩ := fund
  let B := book.states I a z'
  let offset := 2*stepAfter I a y B i₁ + shiftCost J₀ task.plan I a (B.vertex i₀) y
  refine ⟨_,(loosen h nn).project restore offset,eq,?_,?_⟩
  · simp only [projectColumn,baseline,referenceAt,offset,shiftCost,B] at saved ⊢
    grind
  intro e me
  obtain ⟨raw,m,rfl⟩ := List.mem_map.mp me
  have target := loc.insert (submitAll raw m) (form_all m) ((sizes.full mesh).2 _ m) o
  dsimp only at target
  unfold Book.states at eq
  rw [← eq] at target
  exact target

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
