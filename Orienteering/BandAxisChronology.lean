import Orienteering.BandAxisSequence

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


def Precedes (vs : List V) (x y : V) := x = y ∨ (x,y) ∈ Orienteering.Grid.pairs vs

omit [DecidableEq V] in
theorem Precedes.lift (h : Precedes us x y) (sub : List.IsInfix us vs) :
    Precedes vs x y := by
  obtain ⟨l,r,rfl⟩ := sub
  exact h.imp_right (fun m => (Strip.pairs_join ..).mpr
    (.inl ((Strip.pairs_join ..).mpr (.inr (.inl m)))))

omit [DecidableEq V] in
theorem Precedes.left (h : Precedes (chain x es) u v) (ds : Pairs V) :
    Precedes (chain x (es++ds)) u v := by
  apply h.lift
  rw [show chain x (es++ds) = chain x es ++ ds.map Prod.snd by simp [Carve.chain]]
  exact List.infix_append_left

omit [DecidableEq V] in
theorem last_of_chain (tr : Trail x y es) : Strip.ends y (chain x es) := by
  induction tr with
  | nil => exact ⟨[],rfl⟩
  | @cons v x y es _ ih =>
    obtain ⟨s,eq⟩ := ih
    exact ⟨x::s,congrArg (x::·) eq⟩

omit [DecidableEq V] in
theorem split_chain (tr : Trail x y es) (ds : Pairs V) :
    ∃ l, chain x es = l++[y] ∧ chain x (es++ds) = l++chain y ds ∧ l.length = es.length := by
  obtain ⟨l,eq⟩ := last_of_chain tr
  have len := congrArg List.length eq
  simp [Carve.chain] at len
  refine ⟨l,eq,?_,by omega⟩
  rw [show chain x (es++ds) = chain x es ++ ds.map Prod.snd by simp [Carve.chain],eq]
  simp [Carve.chain]

omit [DecidableEq V] in
theorem Precedes.right (h : Precedes (chain y ds) u v) (tr : Trail x y es) :
    Precedes (chain x (es++ds)) u v := by
  obtain ⟨l,_,eq,_⟩ := split_chain tr ds
  rw [eq]
  exact h.lift List.infix_append_right

omit [DecidableEq V] in
theorem across (tr : Trail x y es) (mu : u ∈ chain x es) (mv : v ∈ chain y ds) :
    Precedes (chain x (es++ds)) u v := by
  obtain ⟨l,eq,eq',_⟩ := split_chain tr ds
  rw [eq] at mu
  rw [eq']
  rcases List.mem_append.mp mu with m|m
  · exact .inr ((Strip.pairs_join ..).mpr (.inr (.inr ⟨m,mv⟩)))
  rw [List.mem_singleton.mp m]
  apply Precedes.lift _ List.infix_append_right
  rcases List.mem_cons.mp mv with rfl|k
  · exact .inl rfl
  exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,k,rfl⟩)))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
