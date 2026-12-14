import Orienteering.LandmarkUncut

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


/- Only the side containing the sample recurses here. The ordinary field
argument handles the other side, with the same global adjustment allowance. -/
include par long all in
theorem collect_with_sample
    (room : fieldAllowance I R R ≤ ε)
    (ed : Strip.Ends x y vs) (nd : vs.Nodup)
    (bound : Strip.Limited I a R vs) (sm : Strip.Small I a R vs)
    (assigned : Assigned I a z' book i₀ i₁ x vs)
    (ordered : OrderedAt I a z' book i₀ i₁ x y R)
    (edge : Grid.fee I a R y (book.node I a z' i₁) = 0)
    (portion : List.IsInfix (route u v xs) vs) :
    Secured I a z' book R ε i₀ i₁ vs (saving c) := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs x y i₀ i₁ with
  | ind k ih =>
    rcases Cuts.split_ends ed with ⟨rfl,rfl⟩ | ⟨o,rfl⟩
    · have bad := portion.length_le
      simp [route] at bad
    have within : WithinStrip I a R x y o := ⟨nd,bound,sm⟩
    by_cases cut : BreakAt c I a x y R o u v xs
    · obtain ⟨ls,i,j,rs,m,eq,side,lad,lord,rad,rord⟩ :=
        break_partition within portion all assigned ordered cut
      rw [eq] at ed nd bound sm hk ⊢
      obtain ⟨le,re⟩ := Strip.restrict_ends ed
      obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
      obtain ⟨lshort,zero,rshort⟩ := short_children sm
      have lk : (ls++[i]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have rk : (j::rs).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have llim := Strip.limit_left bound
      have rlim := Strip.limit_right bound
      have bridge : Grid.fee I a R i (book.node I a z' m) = 0 := by rw [rad.start]; exact zero
      have nn := Rat.le_of_lt par.pos
      rcases side with l | r
      · have left := ih _ lk le lnd llim lshort lad lord bridge l rfl
        have right : Secured I a z' book R ε m i₁ (j::rs) 0 :=
          collect_fields all.scale all.ordinary nn room re rnd rlim rshort rlim rad rord edge
        simpa only [Rat.add_zero] using left.join right nd
      have left : Secured I a z' book R ε i₀ m (ls++[i]) 0 :=
        collect_fields all.scale all.ordinary nn room le lnd llim lshort llim lad lord bridge
      have right := ih _ rk re rnd rlim rshort rad rord edge r rfl
      simpa only [Rat.zero_add] using left.join right nd
    exact uncut par within long portion all assigned ordered cut edge ε

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
