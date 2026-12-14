import Orienteering.LandmarkListed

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


/-- q and d are fixed integers: use a ball of radius (q+1)R
and sample at one (d+1)-st of that radius. -/
def index₀ : Nat := 25000000000000000
def pairQuota := 100*index₀
def sampleQuota (d : Nat) := Landmark.scale index₀ pairQuota * (d+1)
def settingFor (q d : Nat) (R : Rat) : Config :=
  ⟨((q+1:Nat):Rat)*R,index₀,pairQuota,sampleQuota d⟩

def spacing (q d : Nat) (R : Rat) := (settingFor q d R).width / ((d+1:Nat):Rat)

theorem settings (q d : Nat) (pos : 0 < R) : Parameters (settingFor q d R) R := by
  refine ⟨pos,?_,by change 25000000000000000 ≤ (index₀:Rat); decide, Nat.le_refl _⟩
  have le := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show 1 ≤ q+1 from Nat.succ_pos _)) (Rat.le_of_lt pos)
  change R ≤ ((q+1:Nat):Rat)*R
  grind

theorem spacing_eq (q d : Nat) (R : Rat) :
    ((d+1:Nat):Rat)*spacing q d R = (settingFor q d R).width := by
  rw [spacing,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr (Nat.succ_pos _)))

theorem samples_fit (q d : Nat) (pos : 0 < R) :
    0 ≤ spacing q d R ∧ 12*R ≤ ((12*(d+1)+1:Nat):Rat)*spacing q d R ∧
    (Landmark.scale index₀ pairQuota:Rat)*(settingFor q d R).width ≤
      (sampleQuota d:Rat)*spacing q d R := by
  have eq := spacing_eq q d R
  have h := (settings q d pos).wide
  have nn : 0 ≤ spacing q d R := by
    apply Rat.le_of_lt
    apply Rat.not_le.mp
    intro hn
    have := Rat.mul_le_mul_of_nonneg_left hn (Rat.natCast_nonneg (a := d+1))
    rw [eq,Rat.mul_zero] at this
    grind
  refine ⟨nn,?_,?_⟩
  · rw [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc,eq]
    grind
  rw [sampleQuota,Rat.natCast_mul,Rat.mul_assoc,eq]
  exact Rat.le_refl

structure AllLight (I : Instance V) (a : V) (R : Rat) (q d : Nat) (vs : List V) : Prop where
  small : ¬ Contains I a R (settingFor q d R) vs
  cover : ∀ u v xs, List.IsInfix (route u v xs) vs → Strip.Small I a R (route u v xs) →
    (∀ z ∈ route u v xs, I.d u z ≤ (settingFor q d R).width) →
      Refine.Light I (12*(d+1)) (sampleQuota d) (spacing q d R) u (xs++[v])

omit [DecidableEq V] in
theorem segment_choice (q d : Nat) (pos : 0 < R) (lim : Strip.Limited I a R vs) :
    AllLight I a R q d vs ∨ Contains I a R (settingFor q d R) vs := by
  by_cases hit : Contains I a R (settingFor q d R) vs
  · exact .inr hit
  refine .inl ⟨hit,?_⟩
  intro u v xs seg small center
  have restricted : Strip.Limited I a R (route u v xs) := by
    obtain ⟨ls,rs,eq⟩ := seg
    rw [← eq] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  obtain ⟨nn,le,big⟩ := samples_fit q d pos
  rcases Refine.strip_samples (x := u) (xs := xs ++ [v]) (sampleQuota d)
    (Rat.le_of_lt pos) restricted small nn le with light | long
  · exact light
  exact False.elim (hit ⟨u,v,xs,⟨center,_,big,long⟩,small,seg⟩)

theorem samples_or_walk (q d : Nat) (nd : (route a z' o).Nodup)
    (radius : Grid.Maximum I a (Grid.pairs (route a z' o)) R) :
    AllLight I a R q d (route a z' o) ∨
    ∃ w ∈ walks (Program.family I (networks I (settingFor q d)) (Grid.size I)) a z',
      reward I a z' o ≤ reward I a z' w ∧ excess I a z' w ≤ 2*excess I a z' o := by
  have pos := (Grid.Maximum.guessed I radius).2
  exact (segment_choice q d pos radius.bound).imp_right
    (listed (choose := settingFor q d) (settings q d pos) nd radius)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
