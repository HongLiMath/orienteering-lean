import Orienteering.LandmarkLines
import Orienteering.LandmarkBall
import Orienteering.LandmarkPrepared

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

variable (h : Sampled I task xs zs chosen) (mesh : Mesh I task js limit η m)
  (sizes : Counts I task h₀) (outside : Outside I task xs zs js limit η ρ)


include h in
theorem Sampled.geometry : FitsAt I task :=
  fun _ pos => ball_fits (I := I) (b := task.plan) h.start h.finish h.gap pos
    (Rat.le_of_lt h.wp) task.u task.v task.marks

include h mesh sizes in
theorem split_or_column (nn : 0 ≤ ρ) :
    Splits I task zs js limit η ρ m ∨ Funded I task zs js limit η ρ m h₀ :=
  (split_here h mesh nn).imp_right (fun out => coherent h mesh sizes out h.geometry nn)

/-- The guesses precede the choice of the common grid. The comparison
subpath and its landmarks enter the proof at different quantifiers. -/
theorem heavy_alternative (pw : Loops.WithinStrip I a size₀ x y zs)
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
          ∀ js limit η ρ m, Mesh J d js limit η m → 0 ≤ ρ →
            Splits J d zs js limit η ρ m ∨
              Funded J d zs js limit η ρ m (allBound n k I.vertices.length) := by
  obtain ⟨ps,mp,marks,mm,ok,good⟩ :=
    prepared pw seg sub nn wp room central huge many large heavy first last
  refine ⟨ps,mp,marks,mm,ok,?_⟩
  intro A ax ay incl
  obtain ⟨sizes,ch,h⟩ := good A ax ay incl
  exact ⟨sizes,fun _ _ _ _ _ g nn => split_or_column h g sizes nn⟩

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
