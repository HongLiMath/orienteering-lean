import Orienteering.LandmarkTask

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


def plan (a x y : V) (first last : Nat) : Plan V :=
  ⟨[],[⟨x,y,fun z => decide (z = x),fun z => decide (z = y)⟩],
    fun _ => true,1,a,x,y,first,last⟩

def runTask (a x y : V) (first last : Nat) (A : V → Bool) (u v : V)
    (marks : List V) (width : Rat) (idx n k : Nat) : Task V :=
  ⟨plan a x y first last,A,u,v,marks,width,(idx:Rat)*width,n,k⟩

theorem prepared (pw : Loops.WithinStrip I a size₀ x y zs)
    (seg : (route u v xs).Sublist (route x y zs))
    (sub : (steps u v xs).Sublist (steps x y zs))
    (nn : 0 ≤ size₀) (wp : 0 < width) (room : size₀ ≤ width)
    (central : ∀ z ∈ route u v xs, I.d u z ≤ width)
    (huge : 25000000000000000 ≤ (idx:Rat)) (many : 100*idx ≤ n)
    (large : (scale idx n:Rat)*width ≤ (k:Rat)*t)
    (heavy : Refine.Heavy I k t u (xs++[v])) (first last : Nat) :
    ∃ ps ∈ words I.vertices 418, ∃ marks ∈ Refine.landmarks I k,
      (∀ z ∈ route x y zs, filterAt I x u width ps z) ∧
      ∀ A : V → Bool, A x → A y → (∀ z, A z → z ∈ route x y zs) →
        let d := runTask x x y first last A u v marks width idx n k
        let J := screen I x u width ps
        Counts J d (allBound n k I.vertices.length) ∧
          ∃ chosen, Sampled J d xs zs chosen := by
  obtain ⟨ps,mp,mark,mm,le,ok,every⟩ :=
    strip_long pw seg nn wp room central many large heavy
  refine ⟨ps,mp,mark,mm,ok,?_⟩
  intro A ax ay incl
  have band (z : V) (mz : z ∈ route u v xs) : (screen I x u width ps).d u z ≤ width := by
    rw [screen_metric (ok _ (seg.subset (.head _))) (ok _ (seg.subset mz))]
    exact central z mz
  have keep (z : V) (h : active A u v mark z) : z ∈ route x y zs := by
    rcases Bool.or_eq_true_iff.mp h with fixed | hit
    · exact incl z fixed
    exact seg.subset (((le.append (.refl [v])).cons₂ u).subset (of_decide_eq_true hit))
  obtain ⟨ch,g⟩ := schedule every ax
  refine ⟨fun _ p => rows_count ax p (Rat.le_of_lt wp) ps mp u v mark n k,
    ch,wp,?_,ax,ay,Nat.le_refl 1,keep,sub,central_steps band,g⟩
  exact Rat.mul_le_mul_of_nonneg_right huge (Rat.le_of_lt wp)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
