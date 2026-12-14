import Orienteering.ReturnSides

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

namespace Return
open Virtual Addition
variable {l r limit η τ : Rat} {K : Region V} {qs : List (V → Bool)}
  {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V}

variable (a₀ : Pair I A b l r η limit t m js us ws anchors zs β W L R)


def greatest (a b c : Rat) :=
  if a ≤ b then (if b ≤ c then c else b) else (if a ≤ c then c else a)

theorem greatest_bounds (a b c : Rat) :
    a ≤ greatest a b c ∧ b ≤ greatest a b c ∧ c ≤ greatest a b c := by
  unfold greatest; split <;> split <;> grind

noncomputable def budget (I : Instance V) (A : V → Bool) (b : Plan V) (l r η t : Rat)
    (us ws : V → List (Atom V)) (anchors zs : List V) (W : Rat)
    (L R : Discount.Gap.Slot V → Rat) :=
  greatest (sideBill I A b l η t us anchors zs W L R)
    (Mix.budget I A b l η t us anchors zs W L R (b.H.length+6*I.vertices.length+1))
    (sideBill I A b r η t ws anchors zs W L R)

/- The three proofs describe a single sequence. A jump uses exactly
one candidate, so the largest of the three bounds suffices. -/
include a₀ in
theorem Pair.bridge (left : minimalAt I A b l t zs xs) (right : minimalAt I A b r t zs ys)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : table I A b l r η m ⊆ slot.menu) :
    Bridge slot (4*l) (budget I A b l r η t us ws anchors zs W L R)
      (ordinaryAt I A b l xs) (ordinaryAt I A b r ys) := by
  have hit : region I A b l t zs b.x := .inl (.head _)
  obtain ⟨p,mem,d⟩ := a₀.grid.block hit
  have first := a₀.start left d target base (fun _ e => items
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl e)))))))
  have cross := (a₀.setup d).exchange target base (fun _ e => items
    (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p,mem,e⟩))))))))
  have last := a₀.stop right d target base
    (fun _ e => items (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨p,mem,e⟩)))))) (fun _ e => items (List.mem_append.mpr (.inr e)))
  obtain ⟨a,c,b'⟩ := greatest_bounds (sideBill I A b l η t us anchors zs W L R)
    (Mix.budget I A b l η t us anchors zs W L R (b.H.length+6*I.vertices.length+1))
    (sideBill I A b r η t ws anchors zs W L R)
  unfold budget
  exact (raise_price first (fun _ e => e) rfl (Rat.add_le_add_left.mpr a)).append
    ((raise_price cross (fun _ e => e) rfl (Rat.add_le_add_left.mpr c)).append
      (raise_price last (fun _ e => e) rfl (Rat.add_le_add_left.mpr b')))


end Return

end Restricted

end Orienteering.Growth.Completion
