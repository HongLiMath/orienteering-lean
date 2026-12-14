import Orienteering.LandmarkFamily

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


def localRewards (I : Instance V) [DecidableEq V] (a x y : V) (R : Rat) (lo hi : List V) :=
  Cuts.muted I (Cuts.available I a x y R lo hi)

namespace Guess

def interior (g : Guess V) [DecidableEq V] (c : Config) (I : Instance V) (a x y : V) (R : Rat) :=
  g.data c (Cuts.muted I (Cuts.middle I a x y R)) x

def coreJobs (g : Guess V) [DecidableEq V] (c : Config) (I : Instance V) (a x y : V) (R : Rat) :=
  [job (g.interior c I a x y R) (g.taskOf c x y).activeSet,job I (fun _ => false)]

def flags (g : Guess V) [DecidableEq V] (c : Config) (I : Instance V) (a x y : V) (R : Rat) :=
  Cuts.catalog (g.interior c I a x y R) (g.taskOf c x y).activeSet
    (g.coreJobs c I a x y R) (extent I c.width) (c.step I.vertices.length) (c.ticks I.vertices.length)

omit [DecidableEq V] in
theorem mute_data (g : Guess V) (c : Config) (I : Instance V) (x : V) (p : V → Bool) :
    g.data c (Cuts.muted I p) x = Cuts.muted (g.data c I x) p := by
  have e : (fun z => if filterAt I x g.u c.width g.points z then (if p z then I.w z else 0) else 0) =
      fun z => if p z then (if filterAt I x g.u c.width g.points z then I.w z else 0) else 0 := by
    funext z
    split <;> split <;> rfl
  unfold data screen focused Cuts.muted
  congr 1

theorem erase_data (g : Guess V) (c : Config) (I : Instance V) (a x y : V) (R : Rat)
    (lo hi : List V) :
    Cuts.muted (g.data c (localRewards I a x y R lo hi) x) (Cuts.eraseAtEnds I a x y R lo hi) =
      g.interior c I a x y R := by
  rw [localRewards,interior,mute_data,mute_data,Cuts.erase_eq]

theorem close (nn : 0 ≤ R) (first : filterAt I x g.u c.width g.points x)
    (last : filterAt I x g.u c.width g.points y) (a : V) (lo hi : List V) :
    Cuts.closeToEnds (g.data c (localRewards I a x y R lo hi) x)
      (Cuts.eraseAtEnds I a x y R lo hi) x y (50*R) := by
  intro z m
  let q := filterAt I x g.u c.width g.points
  change (screen I x g.u c.width g.points).d x z ≤ _ ∨
    (screen I x g.u c.width g.points).d y z ≤ _
  by_cases h : q z
  · rw [screen_metric first h,screen_metric last h]
    exact Cuts.erase_close I a x y R lo hi z m
  left
  change I.d (retract x q x) (retract x q z) ≤ _
  rw [retract_first,retract,if_neg h,I.diag]
  grind

end Guess

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
