import Orienteering.BandAxisChildNet

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n} {z₀ : Node V n} {ds : List (Node V n)}

open Carve.Band.Boundary
variable {c : Parameters} {k' : Nat}


/-- The bound holds on every contiguous part of the interval, including
those with endpoints in the interior of a subdivided edge. -/
structure Nets (c : Parameters) (I : Instance V) (g β : Rat)
    (k k' : Nat) (vs : List V) : Prop where
  radius : ∀ x ∈ vs, ∀ z ∈ vs, I.d x z ≤ envelope I β
  nets : ∀ us, List.IsInfix us vs → ∀ z ∈ us,
    ∃ S P : List V, S.length ≤ k+1 ∧ P.length ≤ k'+1 ∧ S ⊆ us ∧ P ⊆ us ∧
      Cuts.Chains I (sampleTime c.M c.K c.C g) S ∧
      (∀ r ∈ S, Cuts.Nearby I (rootRadius g) P r) ∧
      ∀ r ∈ us, I.d z r ≤ coverRadius c g →
        Cuts.Nearby I (sampleTime c.M c.K c.C g) S r

omit [DecidableEq V] in
theorem Nets.part (h : Nets c I g β k k' vs) (seg : List.IsInfix us vs) :
    Nets c I g β k k' us :=
  ⟨fun x m z l => h.radius x (seg.subset m) z (seg.subset l),
    fun _ localPart => h.nets _ (localPart.trans seg)⟩

theorem light_nets (c : Parameters) (light : AllLight I a R q h vs)
    (lim : Strip.Limited I a R vs) (sm : Strip.Small I a R (x::xs))
    (sub : List.IsInfix (x::xs) vs) (nd : (x::xs).Nodup)
    (pos : 0 ≤ R) (scale : R ≤ ((n+1:Nat):Rat)*(131072*(β/2)))
    (nn : 0 ≤ coverRadius c g)
    (wide : 4*coverRadius c g+50*R ≤ (settingFor q h R).width)
    (tp : 0 ≤ sampleTime c.M c.K c.C g)
    (fine : 12*R ≤ ((n+1:Nat):Rat)*sampleTime c.M c.K c.C g)
    (quota : k+1 ≤ sampleQuota h)
    (large : threshold q R ≤ (k:Rat)*sampleTime c.M c.K c.C g)
    (rp : 0 ≤ rootRadius g) (coarse : 12*R ≤ ((n+1:Nat):Rat)*rootRadius g)
    (cap : k'+1 ≤ sampleQuota h) (enough : threshold q R ≤ (k':Rat)*rootRadius g) :
    Nets c (subdivide I n) g β k k' (refined n (x::xs)) := by
  refine ⟨?_,fun _ part _ m => child_net light lim sm sub pos nn wide tp fine quota
    large rp coarse cap enough nd part m⟩
  intro y my z mz
  let J := subdivide I n
  have r := refined_radius nd pos sm (limited_infix lim sub) scale
  have l := r y my
  have b := r z mz
  have e := J.triangle y (.inl x) z
  rw [J.symm y (.inl x)] at e
  have eq : envelope J β = envelope J (β/2) + envelope J (β/2) := by
    unfold envelope
    rw [← Rat.mul_add]
    have b : 12*(131072*β) = 12*(131072*(β/2)) + 12*(131072*(β/2)) := by grind
    rw [b]
  rw [eq]
  apply Rat.le_trans e
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
