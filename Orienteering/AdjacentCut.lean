import Orienteering.InsideRules
import Orienteering.ExpansionSize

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

variable {ps qs : List (V → Bool)} {p : V → Bool} {μ fee : Rat}

open Addition (Masks)

variable {K L R : Region V} {b₀ : V → Bool}

open Side


theorem Addition.side (u : Addition I A l r η fs s us ps) (bound : (links fs).length ≤ n)
    (cut : Truncation H X B) (pos : 0 ≤ ε)
    (loss : total (measured (lost H) us) I.vertices ≤ ε) (incl : ∀ z, A z = true → X z) :
    Side I A r l (charge I.vertices.length η) ε n fs s us H X B ps :=
  ⟨u.history,u.ledger,bound,cut,pos,loss,fun _ t => u.member t,
    fun _ d _ v => u.safe v d,u.allocation incl⟩

structure Neighbors (I : Instance V) (A : V → Bool) (l r η ε : Rat)
    (fs : List (Frame V)) (s : State V) (gs : List (Frame V)) (q : State V)
    (us ws : V → List (Atom V)) : Prop where
  middle : Middle I A l r η ε fs s gs q us
  initial : (historyTree fs s).Tree
  goal : (historyTree gs q).Tree
  fsize : fs.length ≤ 3*I.vertices.length
  gsize : gs.length ≤ 3*I.vertices.length
  close : CloseEdges I fs (historyTree gs q) ε
  loss : total (measured (lost (joint fs s gs q)) ws) I.vertices ≤ ε
  extra : Addition I A l r η gs q ws (commonRules I gs q fs s)

theorem neighbors_at (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η)
    (diam : ∀ z, I.d x z ≤ limit)
    (f : Ledger I A l (run I A l).periods (run I A l).last us)
    (g : Ledger I A r (run I A r).periods (run I A r).last ws) :
    Neighbors I A l r η (2 * error I.vertices.length η)
      (run I A l).periods (run I A l).last (run I A r).periods (run I A r).last us ws := by
  have gap := local_gap here pair
  have pos := Rat.le_trans gap.low gap.order
  have fit (z) := Rat.le_trans (diam z) cover
  refine ⟨middle_at_grid here pair fixed mesh cover diam f,complete_tree I fixed gap.low,
    complete_tree I fixed pos,length_bound I A gap.low,length_bound I A pos,
    fun _ _ e => exchange_cost here pair fixed mesh fit e,?_,at_grid here pair fixed mesh cover diam g⟩
  apply lost_bound g f (fun _ => and_comm)
  intro t w
  have both := endpoint_prices here pair fixed mesh fit w
  exact ⟨both.2,both.1⟩

namespace Neighbors
variable (u : Neighbors I A l r η ε fs s gs q us ws)
include u

theorem leftAdd : Addition I A l l η fs s us [] := by
  refine ⟨u.middle.left,u.middle.ledger,u.initial.spanning,u.extra.mesh,Rat.le_refl,?_,by simp⟩
  intro z no
  have := u.middle.ledger.cap z no
  have := u.extra.mesh
  grind

theorem leftSize : (links fs).length ≤ 3 * I.vertices.length :=
  Nat.le_trans (List.length_filterMap_le ..) u.fsize

theorem rightSize : (links gs).length ≤ 3 * I.vertices.length :=
  Nat.le_trans (List.length_filterMap_le ..) u.gsize

theorem leftTight : CloseEdges I fs (historyTree fs s) ε := by
  intro i j e
  rw [u.middle.left.tight e]
  have := u.middle.nonneg
  grind

end Neighbors

end

end Orienteering.Growth.Param
