import Orienteering.LandmarkSamples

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

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}


/-- The variation threshold is independent of the fineness parameter d. -/
def threshold (q : Nat) (R : Rat) :=
  (Landmark.scale index₀ pairQuota : Rat) * (((q+1:Nat):Rat)*R)

theorem threshold_eq (q d : Nat) (R : Rat) :
    (sampleQuota d:Rat)*spacing q d R = threshold q R := by
  rw [sampleQuota,Rat.natCast_mul,Rat.mul_assoc,spacing_eq]
  rfl

variable {q d₀ : Nat} (light : AllLight I a R q d₀ vs)
    (seg : List.IsInfix (route u v xs) vs) (sm : Strip.Small I a R (route u v xs))
    (center : ∀ z ∈ route u v xs, I.d u z ≤ (settingFor q d₀ R).width)

include light seg sm center in
omit [DecidableEq V] in
theorem AllLight.variation (order : ys.Sublist (route u v xs))
    (len : ys.length ≤ 2*sampleQuota d₀+1) :
    Strip.along I.d ys < threshold q R := by
  apply Rat.not_le.mp
  intro bad
  apply light.small
  refine ⟨u,v,xs,⟨center,spacing q d₀ R,?_,ys,word_mem _ _ _ I.complete len,order,?_⟩,sm,seg⟩
  · change threshold q R ≤ (sampleQuota d₀:Rat)*spacing q d₀ R
    rw [threshold_eq]
    exact Rat.le_refl
  change (sampleQuota d₀:Rat)*spacing q d₀ R ≤ _
  rw [threshold_eq]
  exact bad

include light seg sm center in
omit [DecidableEq V] in
theorem AllLight.subdivision {zs : List (Refine.Node V n)}
    (order : zs.Sublist (Refine.expand n u (xs++[v])))
    (len : zs.length ≤ sampleQuota d₀) :
    Strip.along (Refine.subdivide I n).d (.inl u::zs) < threshold q R := by
  obtain ⟨orig,m,l,le⟩ := Refine.original_sample I order
  have h := light.variation seg sm center (m.cons₂ u) (by rw [List.length_cons]; omega)
  exact Rat.not_le.mp (fun ge => Rat.not_le.mpr h (Rat.le_trans ge le))

/- The same absence of a heavy segment supplies nets at several
different radii. This is needed before grouping samples into small sets. -/
include light seg sm center in
omit [DecidableEq V] in
theorem AllLight.another_scale (pos : 0 ≤ R) (lim : Strip.Limited I a R vs)
    (nn : 0 ≤ t) (fine : 12*R ≤ ((n+1:Nat):Rat)*t) (cap : k ≤ sampleQuota d₀)
    (large : threshold q R ≤ (k:Rat)*t) :
    Refine.Light I n k t u (xs++[v]) := by
  have sub : Strip.Limited I a R (route u v xs) := by
    obtain ⟨ls,rs,eq⟩ := seg
    rw [← eq] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  rcases Refine.strip_samples (x := u) (xs := xs++[v]) k pos sub sm nn fine with ok | bad
  · exact ok
  obtain ⟨ys,mem,order,le⟩ := bad
  have len : ys.length ≤ 2*k+1 := word_length mem
  exact False.elim (Rat.not_le.mpr (light.variation seg sm center order (by omega))
    (Rat.le_trans large le))

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
