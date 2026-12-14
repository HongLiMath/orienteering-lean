import Orienteering.BandAssembly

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

def windowBuilder (I : Instance V) : Builder V :=
  Parallel.union (networks I (settingFor q s.fineDepth)) (s.windowNetwork I)

theorem include_branch (pos : 0 < R)
    (src : AtPath I (networks I (settingFor q s.fineDepth)) a₀ finish o R ∨
      AtPath I (s.windowNetwork I) a₀ finish o R) :
    AtPath I (s.windowBuilder I) a₀ finish o R := by
  have left : ∃ p, Parallel.Ends I a₀ finish
      (networks I (settingFor q s.fineDepth) a₀ finish R) p := by
    rw [networks,if_pos pos]
    exact ⟨_,Parallel.book ..⟩
  have right : ∃ p, Parallel.Ends I a₀ finish (s.windowNetwork I a₀ finish R) p := by
    rw [windowNetwork,if_pos pos]
    exact ⟨_,Parallel.book ..⟩
  obtain ⟨_,l⟩ := left
  obtain ⟨_,r⟩ := right
  exact Parallel.either l r src


theorem at_or_unpaid (ep : 16777216 ≤ E)
    (count : 536870912 ≤ extra/2+1) (size : Band.widthFor (extra/2+1) ≤ q)
    (nd : (route a₀ finish o).Nodup)
    (rad : Grid.Maximum I a₀ (Grid.pairs (route a₀ finish o)) R) :
    AtPath I (s.windowBuilder I) a₀ finish o R ∨
      (AllLight I a₀ R q s.fineDepth (route a₀ finish o) ∧
      s.Unpaid I a₀ R (route a₀ finish o)) := by
  have pos := (Grid.Maximum.guessed I rad).2
  rcases samples_or_records q s.fineDepth nd rad with light | heavy
  · by_cases bad : s.Unpaid I a₀ R (route a₀ finish o)
    · exact .inr ⟨light,bad⟩
    obtain ⟨labels,valid,js,limit,η,m,ε,cols,path,coh,eq,nn,room,ncols⟩ :=
      s.windowFull ep count size nd rad light bad
    exact .inl (s.include_branch pos (.inr
      ⟨⟨labels,valid⟩,build_records path coh eq nn room ncols⟩))
  exact .inl (s.include_branch pos (.inl heavy))

theorem records_from_deficits (ep : 16777216 ≤ E)
    (count : 536870912 ≤ extra/2+1) (size : Band.widthFor (extra/2+1) ≤ q) (I : Instance V)
    (remaining : ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
      ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
        AllLight I a R q s.fineDepth (route a b o) → s.Unpaid I a R (route a b o) →
        AtPath I (s.windowBuilder I) a b o R) :
    Records I (s.windowBuilder I) (Grid.size I) := by
  intro a b ne o nd inc R rad
  rcases s.at_or_unpaid ep count size nd rad with done|⟨light,unpaid⟩
  · exact done
  exact remaining a b ne o nd inc R rad light unpaid

end Scales

end Orienteering.Discount.Carve
