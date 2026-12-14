import Orienteering.BandAxisEnvelope

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n}

variable {z₀ : Node V n}

/-- The analyst fixes the window plans and the mandatory anchors.
The algorithm enumerates exactly the same type of guess regardless
of which subpaths the proof uses to witness the sample bounds. -/
theorem sampling_guess {k' : Nat} (c : Parameters) (light : AllLight I a R q h vs)
    (lim : Strip.Limited I a R vs) (sm : Strip.Small I a R (x::xs))
    (sub : List.IsInfix (x::xs) vs) (nd : (x::xs).Nodup)
    (pos : 0 ≤ R) (scale : R ≤ ((n+1:Nat):Rat)*(131072*β))
    (nn : 0 ≤ coverRadius c g)
    (wide : 4*coverRadius c g+50*R ≤ (settingFor q h R).width)
    (tp : 0 ≤ sampleTime c.M c.K c.C g)
    (fine : 12*R ≤ ((n+1:Nat):Rat)*sampleTime c.M c.K c.C g)
    (quota : k ≤ sampleQuota h)
    (large : threshold q R ≤ (k:Rat)*sampleTime c.M c.K c.C g)
    (rp : 0 ≤ rootRadius g) (coarse : 12*R ≤ ((n+1:Nat):Rat)*rootRadius g)
    (cap : k' ≤ sampleQuota h) (enough : threshold q R ≤ (k':Rat)*rootRadius g)
    (ps : List (Part (Node V n))) (Z : List (Node V n))
    (steps : ps.length ≤ c.M) (sz : ∀ p ∈ ps, Short c.M p)
    (anchors : Z ⊆ refined n (x::xs)) (starts : centres ps ⊆ refined n (x::xs))
    (maxA : Z.length+(centres ps).length*(k'+1) ≤ c.M)
    (maxF : (centres ps).length*(k+1) ≤ c.U) :
    ∃ w ∈ guesses (subdivide I n) c.M c.U, w.steps = ps ∧ Z ⊆ w.anchors ∧
      Sampling c (subdivide I n) (.inl x) g β w (refined n (x::xs)) := by
  obtain ⟨S,P,lenS,lenP,thin,pins,roots,ch⟩ :=
    gather (subdivide I n) (centres ps) (fun z m =>
      window_net light lim sm sub pos nn wide tp fine quota large rp coarse cap enough (starts m))
  let w : Guess (Node V n) := ⟨Z++P,S,ps⟩
  have b : Bounded c.M c.U w :=
    ⟨by change (Z++P).length ≤ _; rw [List.length_append]; omega,
      Nat.le_trans lenS maxF,steps,sz⟩
  refine ⟨w,(guess_mem _).mpr b,rfl,fun _ m => List.mem_append.mpr (.inl m),
    thin,?_,starts,refined_radius nd pos sm (limited_infix lim sub) scale,?_,ch⟩
  · exact fun _ m => (List.mem_append.mp m).elim (fun h => anchors h) (fun h => pins h)
  intro v m
  obtain ⟨z,k,d⟩ := roots v m
  exact ⟨z,List.mem_append.mpr (.inr k),d⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
