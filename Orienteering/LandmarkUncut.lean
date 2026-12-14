import Orienteering.LandmarkPartition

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

variable (par : Parameters c R) (pw : WithinStrip I a R x y zs)
    (long : LongSegment I c u v xs) (seg : List.IsInfix (route u v xs) (route x y zs))

variable (all : Equipped c I a z' R book) (ad : Assigned I a z' book i₀ i₁ x (route x y zs))
    (ord : OrderedAt I a z' book i₀ i₁ x y R)


theorem masked_credit (vs : List V) (ok : ∀ z, p z → z ∉ board.past i₀ ∧ z ∈ board.past i₁) :
    value (Cuts.muted I p) vs ≤ value I (Loops.fresh board i₀ i₁ vs) := by
  suffices ∀ ws, Orienteering.collect (Cuts.muted I p) vs ws ≤
      Orienteering.collect I (Loops.fresh board i₀ i₁ vs) ws from this I.vertices
  intro ws
  induction ws with
  | nil => exact Rat.le_refl
  | cons z ws ih =>
    have := I.positive z
    have paid : z ∈ vs → p z → z ∈ Loops.fresh board i₀ i₁ vs :=
      fun m h => fresh_mem.mpr ⟨m,ok z h⟩
    have one : (if z ∈ vs then (Cuts.muted I p).w z else 0) ≤
        (if z ∈ Loops.fresh board i₀ i₁ vs then I.w z else 0) := by
      simp only [Cuts.muted]
      by_cases m : z ∈ vs
      · rw [if_pos m]
        by_cases h : p z
        · rw [if_pos h, if_pos (paid m h)]
          exact Rat.le_refl
        rw [if_neg h]; split <;> grind
      rw [if_neg m]; split <;> grind
    rw [Orienteering.collect,Orienteering.collect]
    generalize (if z ∈ vs then (Cuts.muted I p).w z else 0) = a at one ⊢
    generalize (if z ∈ Loops.fresh board i₀ i₁ vs then I.w z else 0) = b at one ⊢
    grind

def Secured (I : Instance V) [DecidableEq V] (a b : V) (book : Book V) (R ε : Rat)
    (i j : Nat) (vs : List V) (gain : Rat) :=
  ∃ save k, Portion I a b book R ε i j vs save k ∧ k ≤ vs.length ∧
    gain ≤ save + (vs.length:Rat)*Grid.unit I R

theorem Secured.join {h k : Rat}
    (left : Secured I a z' book R ε i₀ i₁ ls h)
    (right : Secured I a z' book R ε i₁ i₂ rs k) (nd : (ls++rs).Nodup) :
    Secured I a z' book R ε i₀ i₂ (ls++rs) (h+k) := by
  obtain ⟨s,k₀,p,m,w⟩ := left
  obtain ⟨t,l,q,n,v⟩ := right
  refine ⟨_,_,p.concat q nd,?_,?_⟩
  · rw [List.length_append]; omega
  rw [List.length_append,Rat.natCast_add,Rat.add_mul]
  grind

def saving (c : Config) := 900000000*(500*c.width)

include par pw long seg all ad ord in
theorem uncut
    (none : ¬ BreakAt c I a x y R zs u v xs)
    (edge : Grid.fee I a R y (book.node I a z' i₁) = 0) (ε : Rat) :
    Secured I a z' book R ε i₀ i₁ (route x y zs) (saving c) := by
  let B := book.states I a z'
  let mask := Cuts.available I a x y R (B.past i₀) (B.past i₁)
  have last : y ∈ route x y zs := .tail _ (List.mem_append.mpr (.inr (.head _)))
  have seen : ∀ v ∈ route x y zs, mask v = true :=
    fun v m => Cuts.available_on (Rat.le_of_lt par.pos) pw.limited (route_ends ..) v m (ad.region v m)
  rcases dichotomy par pw long seg (B.past i₀) (B.past i₁) with found | ⟨p,mem,credit,price⟩
  · exact False.elim (none found)
  have prize : reward I x y zs ≤ value I (Loops.fresh B i₀ i₁ (route x y p)) := by
    rw [← muted_reward I x y zs seen]
    exact Rat.le_trans credit (masked_credit _ (fun _ => Cuts.available_in ord
      (ad.region x (.head _)) (ad.region y last)))
  have cost : length I x y p + (I.d a y - I.d a x) + saving c ≤ 2*length I x y zs := by
    have := I.triangle a x y
    unfold saving
    grind
  have one := direct_component x y zs p ε (all.fixed_walk ad mem) ad.right ad.start ad.nested
    prize cost
  have short := pw.zero (Rat.le_of_lt par.pos)
  have src := ad.start
  rw [← src] at short one ⊢
  refine ⟨_,_,short_portion one short edge,by simp [route],?_⟩
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := (route (book.node I a z' i₀) y zs).length))
    (Grid.unit_pos I (Rat.le_of_lt par.pos))
  grind

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
