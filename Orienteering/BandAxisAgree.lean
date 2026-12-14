import Orienteering.BandAxisPosition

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

theorem window_agreement (nn : 0 ≤ β) (L : DP.Labels V) (i j : Nat)
    (hit : Contacts I a R β (posts x y w) vs)
    (ord : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β)
    (keep : ∀ z ∈ vs, f z) (sub : us ⊆ vs)
    (pos : Positioned (I.d a) x y β (gaps w.steps) us) :
    Carve.Agrees I (localMetric I L i j a x (posts x y w) β nn f) us := by
  intro u mu v mv
  let q := coord I a x (posts x y w) β f
  let K := focused (baseMetric I L i j x f) x (available I a x (posts x y w) β f)
  have allowedPair : legal q (posts x y w) β (u,v) := by
    apply legal_iff.mpr
    intro z mz
    have eq (b : V) (m : b ∈ vs) : q b = I.d a b := coord_eq hit keep m x
    simp only [Carve.Band.Boundary.allowed,eq u (sub mu),eq v (sub mv),
      eq z (on_posts hit mz),decide_eq_true_eq]
    obtain ⟨e,me,mem⟩ := List.mem_flatMap.mp mz
    have order := ord.within e me
    have ez : (z = e.1 ∧ e.1 ≠ x) ∨ (z = e.2 ∧ e.2 ≠ y) := by
      unfold ends at mem
      split at mem <;> split at mem <;> simp_all only [List.mem_append,List.mem_singleton,
        List.not_mem_nil,false_or,or_false] <;> grind
    rcases pos e me with ⟨_,l⟩|⟨_,r⟩
    · have p := l _ mu
      have r := l _ mv
      grind
    have p := r _ mu
    have s := r _ mv
    grind
  refine Eq.trans (unchanged K nn allowedPair) ?_
  change I.d (rep I a x (posts x y w) β f u) (rep I a x (posts x y w) β f v) = _
  rw [rep_eq hit keep (sub mu),rep_eq hit keep (sub mv)]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
