import Orienteering.CutLayers
import Orienteering.ParamPrices
import Orienteering.ParamCatalog
import Orienteering.GridWalks

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}


def samples (rs : List Rat) :=
  rs ++ (neighbors rs).map (fun e => (e.1+e.2)/2)

theorem bracket {a b : Rat} (xs : List Rat) (lo : a ≤ lam) (hi : lam ≤ b) :
    ∃ l r, Consecutive (a :: (xs ++ [b])) l r ∧ l ≤ lam ∧ lam ≤ r := by
  induction xs generalizing a with
  | nil => exact ⟨a,b,⟨[],[],rfl⟩,lo,hi⟩
  | cons w ws ih =>
    by_cases c : lam ≤ w
    · exact ⟨a,w,⟨[],ws++[b],rfl⟩,lo,c⟩
    obtain ⟨l,r,⟨pre,suf,eq⟩,u,v⟩ := ih (a := w) (by grind)
    exact ⟨l,r,⟨a::pre,suf,by rw [List.cons_append,List.cons_append]; rw [eq]⟩,u,v⟩

theorem grid_cover (js : List Job) (limit η : Rat) (m : Nat)
    (pos : 0 ≤ lam) (cap : lam ≤ top limit js) :
    ∃ l r, Consecutive (grid js limit η m) l r ∧ l ≤ lam ∧ lam ≤ r :=
  bracket _ pos cap

theorem representative (here : job I A ∈ js) (fixed : A x = true)
    (pos : 0 ≤ lam) (cap : lam ≤ top limit js) (nn : 0 ≤ η) (m : Nat) :
    ∃ u ∈ samples (grid js limit η m), ∀ k ≤ m,
      Agrees (sample I A lam ((k:Rat)*η)) (sample I A u ((k:Rat)*η)) := by
  obtain ⟨l,r,pair,lo,hi⟩ := grid_cover js limit η m pos cap
  by_cases e : lam ∈ grid js limit η m
  · exact ⟨lam,List.mem_append.mpr (.inl e),fun _ _ => ⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
  obtain ⟨meml,memr⟩ := Param.endpoints pair
  have nl : l ≠ lam := fun h => e (h ▸ meml)
  have nr : r ≠ lam := fun h => e (h ▸ memr)
  have a : l < lam := by grind
  have b : lam < r := by grind
  let u := (l+r)/2
  have mid : u + u = l + r := half _
  have low : l < u := by grind
  have high : u < r := by grind
  refine ⟨u,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(l,r),neighbor_pair.mpr pair,rfl⟩)),?_⟩
  intro k mk
  by_cases lt : lam ≤ u
  · exact partition_agreement here pair fixed nn mk a lt high
  obtain ⟨agree,active⟩ := partition_agreement here pair fixed nn mk low (by grind : u ≤ lam) b
  exact ⟨fun v w => (agree v w).symm,fun v => (active v).symm⟩

theorem samples_le (rs : List Rat) : (samples rs).length ≤ 2*rs.length := by
  simp only [samples,List.length_append,List.length_map]
  have := neighbor_length rs
  omega

end

end Orienteering.Growth.Cuts
