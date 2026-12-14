import Orienteering.Truncation

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}

variable {n : Nat} {C : Region V} {a : V} {i j : Nat}


/-- Discard rows paid for by vertices outside the truncation. A price
from any such row that meets the selected tree also meets X. -/
def localRows (B : Region V) (us : V → List (Atom V)) (v : V) :=
  if B v then us v else []

section
omit [DecidableEq V]

theorem local_allocation (alloc : Allocation I T X us l ε) (block : T.block B)
    (sub : Prune.Sub X B) (safe : Safe T x) (xx : X x) :
    Allocation I T X (localRows B us) l ε := by
  constructor
  · exact alloc.error
  · intro z d m
    unfold localRows at m
    split at m
    · exact alloc.owner z d m
    contradiction
  · intro z no
    refine Rat.le_trans ?_ (alloc.cap z no)
    rw [localRows]
    split
    · exact Rat.le_refl
    exact total_nonneg _ (fun d _ => d.nonneg)
  · intro D rule
    rcases alloc.rule rule with sat | outside
    · rcases T.nested (T.member rule) block with db | bd | away
      · left
        intro z dz
        rw [localRows,if_pos (db dz)]
        exact sat _ dz
      · exact (safe rule (bd (sub xx))).elim
      right
      refine ⟨fun _ dz xz => away dz (sub xz),?_⟩
      intro z dz d m
      rw [localRows,if_neg (fun bz => away dz bz)] at m
      contradiction
    right
    refine ⟨outside.1,?_⟩
    intro z dz d m
    unfold localRows at m
    split at m
    · exact outside.2 z dz d m
    contradiction

theorem local_diff (alloc : Allocation I T X us l ε) (block : T.block B)
    (sub : Prune.Sub X B) (xx : X x) (inside : Prune.Sub F B) :
    priceOn I us F - priceOn I us X ≤
      priceOn I (localRows B us) F - priceOn I (localRows B us) X := by
  unfold priceOn
  rw [← sum_sub,← sum_sub]
  apply Prune.Path.compare_sum
  intro z _
  by_cases bz : B z
  · rw [localRows,if_pos bz]; exact Rat.le_refl
  rw [localRows,if_neg bz,total,total]
  have le : total (paid F) (us z) ≤ total (paid X) (us z) := by
    apply Prune.Path.compare_sum
    intro d m
    unfold paid
    split
    · next hit =>
      obtain ⟨y,fy,dy⟩ := hit
      obtain ⟨b,dz⟩ := alloc.owner z d m
      have bd : Prune.Sub B d.cell := by
        rcases T.nested block b with ok | bad | away
        · exact ok
        · exact (bz (bad dz)).elim
        exact (away (inside fy) dy).elim
      rw [if_pos (show hits X d.cell from ⟨x,xx,bd (sub xx)⟩)]
      exact Rat.le_refl
    split
    · exact d.nonneg
    exact Rat.le_refl
  grind

theorem local_chain (I : Instance V) (B : Region V) (us : V → List (Atom V))
    (S : Region V) (v : V) :
    chainPrice I (localRows B us) S v ≤ chainPrice I us S v := by
  apply Prune.Path.compare_sum
  intro z _
  unfold localRows
  split
  · exact Rat.le_refl
  exact total_nonneg _ (fun d _ => lower_chain S v d)

theorem local_payment {E G : Prune.Graph V}
    (alloc : Allocation I T X us l ε) (block : T.block B) (sub : Prune.Sub X B)
    (xx : X x) (safe : Safe T x) (trace : Blocks T E B M) (p : Point T E G M F S v) :
    priceOn I us F - priceOn I us X ≤ l * (rewardSet I (rest F (one v)) - rewardSet I X) +
      chainPrice I us S v + (I.vertices.length : Rat) * ε := by
  have pay := payment p (local_allocation alloc block sub safe xx) (by
    intro z
    by_cases mz : M z
    · exact .inl mz
    by_cases bz : B z
    · exact .inr (.inl (trace.cover bz mz))
    exact .inr (.inr ⟨if_neg bz,fun x => bz (sub x)⟩))
  have le := local_diff (F := F) alloc block sub xx (fun _ a => trace.sub (p.retained a))
  have ch := local_chain I B us S v
  grind

end

end

end Orienteering.Growth.Param
