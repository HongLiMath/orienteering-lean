import Orienteering.BandAxisCore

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

omit [DecidableEq V] in
theorem peak_at_most {Y : Type} {f : Y → Rat} {xs : List Y}
    (nn : 0 ≤ ρ) (b : ∀ y ∈ xs, f y ≤ ρ) : Growth.peak f xs ≤ ρ := by
  induction xs with
  | nil => exact nn
  | cons y ys ih =>
    rw [Growth.peak]
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp b
    split
    · exact ih r
    exact l

omit [DecidableEq V] in
theorem upper_at_most (lim : Rat) (eq : ∀ z, 0 < J.w z → J.w z = I.w z) :
    Growth.upper J lim ≤ Growth.upper I lim := by
  unfold Growth.upper
  refine peak_at_most (Growth.peak_nonneg ..) ?_
  intro z _
  split
  next pos =>
    have h := Growth.peak_ge (fun v => if 0 < I.w v then (lim+1)/I.w v else 0) (I.complete z)
    have m := eq z pos
    rw [m] at pos ⊢
    simpa only [if_pos pos] using h
  exact Growth.peak_nonneg ..

theorem upper_data (c : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (a y : V) (g : Rat) (nn : 0 ≤ β) (w : Guess V) (lim : Rat) :
    Growth.upper (data c I L i j a y g β nn w) lim ≤ Growth.upper I lim := by
  let x := L.vertex i
  let f := trim c I x g β w
  let K := baseMetric I L i j x f
  let us := posts x y w
  apply upper_at_most
  intro z h
  have e : (data c I L i j a y g β nn w).w z =
      if available I a x us β f z then (if assigned L i j z then
        (if f z then I.w z else 0) else 0) else 0 :=
    congrFun (common_profiles K (axis I a x f) x nn us).2 z
  rw [e] at h ⊢
  split at h
  · split at h
    · split at h
      · simp_all only [if_true]
      exact False.elim (Rat.lt_irrefl h)
    exact False.elim (Rat.lt_irrefl h)
  exact False.elim (Rat.lt_irrefl h)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
