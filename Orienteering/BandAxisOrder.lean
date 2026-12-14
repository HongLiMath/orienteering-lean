import Orienteering.BandAxisDistance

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

omit [DecidableEq V] in
theorem same_order (ord : Ordered p x y us es β) (ex : q x = p x)
    (ey : q y = p y) (eq : ∀ z ∈ us, q z = p z) :
    Ordered q x y us es β := by
  refine ⟨ord.low,ord.high,?_,?_⟩
  · intro e m
    have l : q e.1 = p e.1 := by
      by_cases r : e.1 = x
      · rwa [r]
      exact eq _ (ord.low _ m r)
    have r : q e.2 = p e.2 := by
      by_cases k : e.2 = y
      · rwa [k]
      exact eq _ (ord.high _ m k)
    rw [l,r]
    exact ord.within _ m
  apply ord.apart.imp
  rintro e k ⟨ne,nk,m,r,h⟩
  exact ⟨ne,nk,m,r,by rw [eq _ m,eq _ r]; exact h⟩

theorem same_side (ord : Ordered p x y (posts x y w) (gaps w.steps) β)
    (sep : Separate p x y β w)
    (eq : ∀ z ∈ posts x y w, q z = p z) (st : ∀ z ∈ centres w.steps, q z = p z) :
    Separate q x y β w := by
  intro z mz e m
  rw [st z mz]
  rcases sep z mz e m with ⟨ne,h⟩|⟨ne,h⟩
  · exact .inl ⟨ne,by rw [eq _ (ord.low e m ne)]; exact h⟩
  exact .inr ⟨ne,by rw [eq _ (ord.high e m ne)]; exact h⟩

omit [DecidableEq V] in
theorem on_posts (hit : Contacts I a R β us vs) : us ⊆ vs :=
  fun _ m => (hit _ m).1.choose_spec.member

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
