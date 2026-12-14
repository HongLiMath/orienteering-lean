import Orienteering.BandAxisDirect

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

omit [DecidableEq V] in
theorem detour (nn : 0 ≤ β) (hit : Contacts I a R β us vs)
    (matchD : ∀ u ∈ vs, ∀ v ∈ vs, J.d u v = I.d u v)
    (matchP : ∀ u ∈ vs, p u = I.d a u)
    (mx : x ∈ vs) (my : y ∈ vs) (order : I.d a x ≤ I.d a y)
    (bound : I.d x y ≤ limit) (steps : 2*(I.d a y-I.d a x) ≤ limit) :
    (impose J p β nn us).d x y ≤ limit := by
  induction us generalizing x y limit with
  | nil =>
    rw [impose,matchD x mx y my]
    exact bound
  | cons z us ih =>
    obtain ⟨⟨⟨δ,hz⟩,_⟩,others⟩ := List.forall_mem_cons.mp hit
    rw [impose]
    by_cases ok : Carve.Band.Boundary.allowed p z β (x,y)
    · rw [same _ nn ok]
      exact ih others mx my order bound steps
    simp only [Carve.Band.Boundary.allowed,decide_eq_true_eq,matchP x mx,matchP y my,
      matchP z hz.member] at ok
    have l : I.d a x + 5*β < I.d a z := by grind
    have r : I.d a z + 5*β < I.d a y := by grind
    have left := ih others mx hz.member (by grind) (to_post hz mx l) Rat.le_refl
    have right := ih others hz.member my (by grind) (from_post hz my r) Rat.le_refl
    have c : close p z β z := by simp [close]; grind
    apply Rat.le_trans (via_gate _ c x y)
    unfold Carve.Band.Boundary.fee
    grind

theorem space_limit (nn : 0 ≤ β)
    (hit : Contacts I a R β (posts x y w) vs) (keep : ∀ z ∈ vs, trim c I x g β w z)
    (mu : u ∈ vs) (mv : v ∈ vs) (bound : I.d u v ≤ limit)
    (up : 2*(I.d a v-I.d a u) ≤ limit) (down : 2*(I.d a u-I.d a v) ≤ limit) :
    (space c I a x y g β nn w).d u v ≤ limit := by
  let f := trim c I x g β w
  let us := posts x y w
  let K := focused (focused I x f) x (available I a x us β f)
  let p := coord I a x us β f
  have eq (u : V) (mu : u ∈ vs) (v : V) (mv : v ∈ vs) : K.d u v = I.d u v := by
    change I.d (rep I a x us β f u) (rep I a x us β f v) = I.d u v
    rw [show rep I a x us β f u = u from rep_eq hit keep mu x,
      show rep I a x us β f v = v from rep_eq hit keep mv x]
  have ax (u : V) (m : u ∈ vs) : p u = I.d a u := coord_eq hit keep m x
  rcases (Rat.le_total : I.d a u ≤ I.d a v ∨ I.d a v ≤ I.d a u) with h|h
  · exact detour nn hit eq ax mu mv h bound up
  rw [Instance.symm]
  rw [I.symm] at bound
  exact detour nn hit eq ax mv mu h bound down

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
