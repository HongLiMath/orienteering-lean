import Orienteering.LandmarkSegment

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

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}


/-- The flags come from the interior rewards, which are independent of
the two outer states. The distance conditions refer only to the comparison path. -/
def BreakAt (c : Config) (I : Instance V) [DecidableEq V] (a x y : V) (R : Rat)
    (zs : List V) (u v : V) (xs : List V) :=
  ∃ g ∈ guesses I c.k, ∃ f ∈ g.flags c I a x y R,
    Prune.Path.count (fun z => f z = true) (steps x y zs) = 1 ∧
    (∀ z ∈ route x y zs, I.d x z ≤ 3*(50*R) → (f x = true ↔ f z = true)) ∧
    (∀ z ∈ route x y zs, I.d y z ≤ 3*(50*R) → (f y = true ↔ f z = true)) ∧
    (∀ z ∈ route u v xs, f z = true ↔ f u = true)

variable (par : Parameters c R) (pw : WithinStrip I a R x y zs)
    (long : LongSegment I c u v xs) (seg : List.IsInfix (route u v xs) (route x y zs))

include long seg in
theorem with_break
    (mem : g ∈ guesses I c.k) (eq : g.u = u)
    (keep : ∀ z ∈ route x y zs, filterAt I x g.u c.width g.points z)
    (cut : Cuts.Around (g.data c (localRewards I a x y R lo hi) x) x y (50*R) zs
      (protect (g.data c (localRewards I a x y R lo hi) x) g.u c.width) (g.flags c I a x y R)) :
    BreakAt c I a x y R zs u v xs := by
  obtain ⟨f,m,_,one,far,same⟩ := cut
  have here (z w : V) (h : z ∈ route x y zs) (k : w ∈ route x y zs) :
      (g.data c (localRewards I a x y R lo hi) x).d z w = I.d z w :=
    screen_metric (keep _ h) (keep _ k)
  refine ⟨g,mem,f,m,one,?_,?_,?_⟩
  · intro z mz d
    exact far.1 z (by rw [here x z (.head _) mz]; exact d)
  · intro z mz d
    exact far.2 z (by rw [here y z (by simp [route]) mz]; exact d)
  intro z mz
  have zd : (g.data c (localRewards I a x y R lo hi) x).d g.u z ≤ 250*c.width := by
    have le := long.central z mz
    have center := long.central u (.head _)
    rw [I.diag] at center
    rw [here _ z (by rw [eq]; exact seg.sublist.subset (.head _)) (seg.sublist.subset mz),eq]
    grind
  have both : f g.u = f z := same (g.u,z)
    (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨I.complete z,decide_eq_true zd⟩,rfl⟩)
  rw [← both,eq]

include par in
omit [DecidableEq V] in
theorem margin (I : Instance V) :
    allowance I.vertices.length (allBound c.n c.k I.vertices.length) (500*c.width)
      (c.step I.vertices.length) (50*R) + 900000000*(500*c.width) ≤ 0 := by
  have a := par.wp
  have b := par.wide
  have d := Config.fine a I.vertices.length
  exact room _ _ (Config.step_nn a _) (by grind) (by grind) (by grind)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
