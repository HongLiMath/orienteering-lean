import Orienteering.ParallelPath
import Orienteering.BandGlobal

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks
namespace Scales
variable {E q d extra : Nat} {R : Rat} (s : Scales (extra+3) (variationFactor q) E)
    {vs o : List V} {finish : V}

open Program

def builder (I : Instance V) : Builder V :=
  Parallel.union (networks I (settingFor q s.fineDepth)) (s.network I)

theorem merge (pos : 0 < R)
    (src : AtPath I (networks I (settingFor q s.fineDepth)) a₀ finish o R ∨
      AtPath I (s.network I) a₀ finish o R) :
    AtPath I (s.builder I) a₀ finish o R := by
  have left : ∃ p, Parallel.Ends I a₀ finish
      (networks I (settingFor q s.fineDepth) a₀ finish R) p := by
    rw [networks,if_pos pos]
    exact ⟨_,Parallel.book ..⟩
  have right : ∃ p, Parallel.Ends I a₀ finish (s.network I a₀ finish R) p := by
    rw [network,if_pos pos]
    exact ⟨_,Parallel.book ..⟩
  obtain ⟨_,l⟩ := left
  obtain ⟨_,r⟩ := right
  exact Parallel.either l r src

theorem at_or_far (ep : 16777216 ≤ E) (nd : (route a₀ finish o).Nodup)
    (rad : Grid.Maximum I a₀ (Grid.pairs (route a₀ finish o)) R) :
    AtPath I (s.builder I) a₀ finish o R ∨
      (AllLight I a₀ R q s.fineDepth (route a₀ finish o) ∧
      Distant I a₀ q s.fineDepth R (route a₀ finish o)) := by
  have pos := (Grid.Maximum.guessed I rad).2
  rcases s.records_or_distant ep nd rad with h|h|h
  · exact .inl (s.merge pos (.inl h))
  · exact .inl (s.merge pos (.inr h))
  exact .inr h

theorem records_from_long (ep : 16777216 ≤ E) (I : Instance V)
    (remaining : ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
      ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
        AllLight I a R q s.fineDepth (route a b o) → Distant I a q s.fineDepth R (route a b o) →
        AtPath I (s.builder I) a b o R) : Records I (s.builder I) (Grid.size I) := by
  intro a b ne o nd inc R rad
  rcases s.at_or_far ep nd rad with done|⟨light,far⟩
  · exact done
  exact remaining a b ne o nd inc R rad light far

end Scales

end Orienteering.Discount.Carve
