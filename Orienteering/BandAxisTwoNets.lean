import Orienteering.BandAxisBall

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


omit [DecidableEq V] in
theorem small_sweep (nn : 0 ≤ t) (short : Cuts.Fine I t x xs)
    (cap : ∀ A : List V, A.Sublist (x::xs) → A.length ≤ k+1 →
      Strip.along I.d A < (k:Rat)*t) :
    ∃ S : List V, S.length ≤ k+1 ∧ S ⊆ x::xs ∧ Cuts.Chains I t S ∧
      ∀ r ∈ x::xs, Cuts.Nearby I t S r := by
  obtain ⟨S,m,order,result⟩ := Cuts.sample_dichotomy nn short k
  have len := Landmark.word_length m
  rcases result with ok|bad
  · exact ⟨S,len,order.subset,ok⟩
  exact False.elim (Rat.not_le.mpr (cap _ order len) bad.2)

omit [DecidableEq V] in
theorem two_nets {k' : Nat}
    (tp : 0 ≤ t) (rp : 0 ≤ rad)
    (fine : Cuts.Fine I t x xs) (coarse : Cuts.Fine I rad x xs)
    (localPart : List.IsInfix (x::xs) vs) (core : (x::xs).Sublist us)
    (hit : ∀ r ∈ vs, I.d z r ≤ W → r ∈ x::xs)
    (cap : ∀ A : List V, A.Sublist us → A.length ≤ h → Strip.along I.d A < limit)
    (c₁ : k+1 ≤ h) (b₁ : limit ≤ (k:Rat)*t)
    (c₂ : k'+1 ≤ h) (b₂ : limit ≤ (k':Rat)*rad) :
    ∃ S P : List V, S.length ≤ k+1 ∧ P.length ≤ k'+1 ∧
      S ⊆ vs ∧ P ⊆ vs ∧ Cuts.Chains I t S ∧
      (∀ r ∈ S, Cuts.Nearby I rad P r) ∧
      ∀ r ∈ vs, I.d z r ≤ W → Cuts.Nearby I t S r := by
  obtain ⟨S,l₁,s₁,chain,d₁⟩ := small_sweep (k := k) tp fine (fun A sub sz =>
    Rat.not_le.mp (fun ge => Rat.not_le.mpr (cap _ (sub.trans core) (Nat.le_trans sz c₁))
      (Rat.le_trans b₁ ge)))
  obtain ⟨P,l₂,s₂,_,d₂⟩ := small_sweep (k := k') rp coarse (fun A sub sz =>
    Rat.not_le.mp (fun ge => Rat.not_le.mpr (cap _ (sub.trans core) (Nat.le_trans sz c₂))
      (Rat.le_trans b₂ ge)))
  exact ⟨S,P,l₁,l₂,List.Subset.trans s₁ localPart.subset,
    List.Subset.trans s₂ localPart.subset,chain,fun r m => d₂ r (s₁ m),
    fun r m d => d₁ r (hit r m d)⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
