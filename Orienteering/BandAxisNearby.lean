import Orienteering.BandAxisCentres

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

def buffer (c : Parameters) (g : Rat) :=
  rootRadius g + sampleTime c.M c.K c.C g + (c.K:Rat)*g

omit [DecidableEq V] in
theorem rep_mem (fx : f x) (I : Instance V) (a : V) (us : List V) (β : Rat) (v : V) :
    f (rep I a x us β f v) := by
  unfold rep
  rw [retract]
  split <;> assumption

theorem nearby (nn : 0 ≤ β) (small : sampleTime c.M c.K c.C g ≤ 10*β)
    (L : DP.Labels V) (i j : Nat)
    (hit : Contacts I a R β us vs) (start : x ∈ vs)
    (keep : ∀ z ∈ vs, trim c I x g β w z)
    (fine : w.fine ⊆ vs) (cent : centres w.steps ⊆ vs)
    (sg : s.g = g) :
    let J := localMetric I L i j a x us β nn (trim c I x g β w)
    j₀ ∈ (board s J w).groups → around J (buffer c g) j₀ v →
    Cuts.Nearby J (sampleTime c.M c.K c.C g) w.fine v := by
  intro J m h
  obtain ⟨u,ok,d⟩ := h
  obtain ⟨z,mz,du⟩ := near_centre m ok
  rw [sg] at du
  have close : J.d z v ≤ reach c g := by
    have := J.triangle z u v
    unfold reach
    unfold buffer at d
    grind
  let f := trim c I x g β w
  let v' := rep I a x us β f v
  have inScope : I.d z v' ≤ reach c g := by
    have bound := lower_distance I L i j a x us nn f z v
    rw [rep_eq hit keep (cent mz)] at bound
    exact Rat.le_trans bound close
  have on : f v' := rep_mem (keep x start) I a us β v
  obtain ⟨r,mr,dr⟩ := ((trim_iff ..).mp on).2 z mz inScope
  have exactDist := short_dist (I := I) (a := a) (x := x) (us := us) (f := f)
    (u := r) (v := v) nn L i j
  rw [rep_eq hit keep (fine mr)] at exactDist
  refine ⟨r,mr,?_⟩
  have eq : J.d r v = I.d r v' := exactDist (Rat.le_trans dr small)
  rw [eq]
  exact dr

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
