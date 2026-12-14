import Orienteering.BandAxisHalves

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


theorem Halves.gap (h : Halves c I a g z u v y fs gs ps n ps₁ ps₂ ds₁ ds₂ n₁ n₂)
    (tr : Trail x z ts) (ne : ts ≠ []) :
    Halves c I a g x u v y (ts++fs) gs (.gap (x,z)::ps) n
      (.gap (x,z)::ps₁) ps₂ ds₁ ds₂ n₁ n₂ := by
  refine ⟨.gap tr ne h.left,h.right,h.mass,?_,h.count,h.centres,h.pairs,h.joins,?_⟩
  · have := h.size
    simp only [List.length_cons]
    omega
  intro X Y nx ny
  have ny' (m : Y ∈ chain z fs) := ny ((chain_right tr fs).subset m)
  have yz : z ≠ Y := fun eq => ny' (eq ▸ (List.Mem.head _ : z ∈ chain z fs))
  have keep := h.keep X Y nx ny'
  simp only [markers,gaps,List.flatMap_cons,List.append_assoc]
  refine List.Sublist.append ?_ keep
  unfold ends
  simp only [if_neg yz]
  split <;> split <;> simp

theorem Halves.win (h : Halves c I a g z u v y fs gs ps n ps₁ ps₂ ds₁ ds₂ n₁ n₂)
    (w : OneWindow c I a g x z qs ts plan₁ M)
    (sep : ∀ u ∈ chain x ts, ∀ v ∈ Search.centres ps, 8*g < I.d u v) :
    Halves c I a g x u v y (ts++fs) gs (.win x plan₁ qs::ps) (M+n)
      (.win x plan₁ qs::ps₁) ps₂ (ts++ds₁) ds₂ (M+n₁) n₂ := by
  have a₁ := h.mass
  have a₂ := h.size
  have a₃ := h.count
  refine ⟨.win w ?_ h.left,h.right,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro i m j q
    apply sep i m j
    rw [← h.centres]
    exact List.mem_append.mpr (.inl q)
  · simp only [List.length_cons]; omega
  · simp only [windows]; omega
  · simp only [Search.centres,List.append_assoc,h.centres]
  · simp only [reversals,List.append_assoc,h.pairs]
  · simp only [links,List.append_assoc,h.joins]
  intro X Y nx ny
  exact h.keep X Y nx (fun m => ny ((chain_right w.fixed.path fs).subset m))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
