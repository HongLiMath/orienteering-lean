import Orienteering.LandmarkBorder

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

variable (par : Parameters c R)
    (available : Equipped c I a z' R (args.makeBook I a z'))

include par available in
theorem through_strips
    (ed : Strip.Ends (Strip.loc a z' loS) (Strip.loc a z' hiS) vs) (nd : vs.Nodup)
    (lim : Strip.Limited I a R vs) (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (inside : Strip.Inside I a loS hiS vs) :
    Enough c I a z' args R loS hiS vs := by
  have pos := par.pos
  induction hk : vs.length using Nat.strongRecOn generalizing vs loS hiS with
  | ind k ih =>
    rcases Strip.split_or_small I a R vs with sm | ⟨xs,x,y,ys,rfl,big⟩
    · exact border par available ed nd lim sm sub inside
    obtain ⟨le,re⟩ := Strip.restrict_ends ed
    obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
    obtain ⟨pre,post,_⟩ := Strip.midpoint (by grind) lim big
    have left : Strip.Inside I a loS (.before x y) (xs++[x]) := by
      intro v m
      exact ⟨(inside v (List.mem_append.mpr (.inl m))).1,(Strip.side_iff I a x y v).mpr (pre v m)⟩
    have right : Strip.Inside I a (.after x y) hiS (y::ys) := by
      intro v m
      exact ⟨fun hv => post v m ((Strip.side_iff I a x y v).mp hv),
        (inside v (List.mem_append.mpr (.inr m))).2⟩
    have ml := left x (List.mem_append.mpr (.inr (.head _)))
    have mr := right y (.head _)
    have sl : Strip.past I a loS ⊆ Strip.past I a (.before x y) := Strip.nested I x ml.1 ml.2
    have sr : Strip.past I a (.after x y) ⊆ Strip.past I a hiS := Strip.nested_right I y mr.2 mr.1
    have lk : (xs++[x]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have rk : (y::ys).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have L := ih _ lk (loS := loS) (hiS := .before x y) le lnd (Strip.limit_left lim) sl left rfl
    have U := ih _ rk (loS := .after x y) (hiS := hiS) re rnd (Strip.limit_right lim) sr right rfl
    exact Enough.join big nd L U

include par in
omit [DecidableEq V] in
theorem reserve_all (I : Instance V) :
    0 ≤ fieldAllowance I R R ∧
    R/4 + fieldAllowance I R R + (Grid.size I:Rat)*Grid.unit I R ≤ saving c := by
  have a := par.pos
  have b := par.wide
  have eq := Grid.unit_eq I R
  have nn := Grid.unit_pos I (Rat.le_of_lt a)
  have le := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show 1 ≤ Grid.size I from Nat.succ_pos _)) nn
  have h : R/4*4 = R := Rat.div_mul_cancel (by decide)
  rw [Rat.mul_assoc] at eq
  unfold fieldAllowance saving
  constructor <;> grind

/- The whole comparison path may include any number of other strips.
Their common interpolation cost is paid just once. -/
include par in
theorem across_path (nd : (route a z' o).Nodup)
    (lim : Strip.Limited I a R (route a z' o))
    (hit : Contains I a R c (route a z' o)) :
    CoversPath I a z' R (Grid.size I) o ((c.draft I a z' R).makeBook I a z') := by
  have ed : Strip.Ends (Strip.loc a z' .start) (Strip.loc a z' .finish) (route a z' o) :=
    Strip.route_ends a z' o
  have sub : Strip.past I a .start ⊆ Strip.past I a .finish := List.nil_subset _
  have inside : Strip.Inside I a .start .finish (route a z' o) :=
    fun z _ => ⟨List.not_mem_nil,I.complete z⟩
  obtain ⟨save,k,p,count,_,win⟩ :=
    through_strips par (c.equipped I a z' par.pos) ed nd lim sub inside
  have len : (route a z' o).length ≤ Grid.size I := Nat.le_succ_of_le
    (nodup_bound _ _ nd (fun _ _ => I.complete _))
  obtain ⟨nn,fit⟩ := reserve_all par I
  refine ⟨_,save,k,nn,?_,by omega,?_⟩
  · have ge := win hit
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len)
      (Grid.unit_pos I (Rat.le_of_lt par.pos))
    grind
  rw [port_finish] at p
  exact p

include par in
theorem Config.decomposition (nd : (route a z' o).Nodup)
    (lim : Strip.Limited I a R (route a z' o))
    (hit : Contains I a R c (route a z' o)) :
    Decomposition I a z' (((c.draft I a z' R).makeBook I a z').network I a z') (Grid.size I) o R := by
  obtain ⟨_,_,_,nn,margin,count,p⟩ := across_path par nd lim hit
  exact p.complete nn margin count

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
