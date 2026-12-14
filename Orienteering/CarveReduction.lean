import Orienteering.CarveAssembly
import Orienteering.LandmarkRemaining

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
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


variable {o : List V}

theorem records_or_distant (ep : 16777216 ≤ E) (nd : (route a₀ finish o).Nodup)
    (radius : Grid.Maximum I a₀ (Grid.pairs (route a₀ finish o)) R) :
    AtPath I (networks I (settingFor q s.fineDepth)) a₀ finish o R ∨
    AtPath I (s.network I) a₀ finish o R ∨
    (AllLight I a₀ R q s.fineDepth (route a₀ finish o) ∧
      Distant I a₀ q s.fineDepth R (route a₀ finish o)) := by
  rcases samples_or_records q s.fineDepth nd radius with light | heavy
  · right
    by_cases far : Distant I a₀ q s.fineDepth R (route a₀ finish o)
    · exact .inr ⟨light,far⟩
    obtain ⟨labels,valid,js,limit,η,m,ε,cols,path,coh,eq,nn,room,count⟩ :=
      s.full ep nd radius light far
    exact .inl ⟨⟨labels,valid⟩,build_records path coh eq nn room count⟩
  exact .inl heavy

def both (I : Instance V) (remaining : Lists V) : Lists V :=
  Landmarks.together I q s.fineDepth (fun x y =>
    Orienteering.walks (Program.family I (s.network I) (Grid.size I)) x y ++ remaining x y)

theorem to_distant (ep : 16777216 ≤ E) (L : Lists V)
    (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (long : ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
      ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
        AllLight I a R q s.fineDepth (route a b o) → Distant I a q s.fineDepth R (route a b o) →
        ∃ w ∈ L a b, reward I a b o ≤ reward I a b w ∧ excess I a b w ≤ 2*excess I a b o) :
    Covers I (s.both I L) := by
  apply Landmarks.reduction _ _ _ metric
  intro a b ne o nd inc R radius light
  by_cases distant : Distant I a q s.fineDepth R (route a b o)
  · obtain ⟨w,m,h⟩ := long a b ne o nd inc R radius light distant
    exact ⟨w,List.mem_append.mpr (.inr m),h⟩
  obtain ⟨w,m,h⟩ := Program.from_decomposition (D:=s.network I) (Nat.le_refl _) nd radius
    (s.full ep nd radius light distant)
  exact ⟨w,List.mem_append.mpr (.inl m),h⟩

end Scales

end Orienteering.Discount.Carve
