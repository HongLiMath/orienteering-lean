import Orienteering.LandmarkWhole

namespace Orienteering.Program
open DP Growth.Completion.Restricted.Series.Loops
variable {V : Type} [DecidableEq V] {I : Instance V} {D : Builder V}
    {n : Nat} {a b : V} {o : List V} {R : Rat}

/-- A pathwise form of decreasing. Only this comparison path is used,
so separate constructions can be combined before proving Records. -/
theorem from_decomposition (sufficient : Grid.size I ≤ n)
    (simple : (route a b o).Nodup)
    (radius : Grid.Maximum I a (Grid.pairs (route a b o)) R)
    (dec : Decomposition I a b (D a b R) n o R) :
    ∃ w ∈ walks (family I D n) a b, reward I a b o ≤ reward I a b w ∧
      excess I a b w ≤ 2 * excess I a b o := by
  obtain ⟨l,valid,js,limit₀,η,m,ε,cols,path,coh,eq,nn,room,count⟩ := dec
  obtain ⟨s,ss,initial,chain,stages⟩ := build_records path coh eq nn room count
  obtain ⟨h,hm,pos,le,margin⟩ := Grid.general_scale I simple radius
  let N := D a b R
  let g := compile N n h
  have member : g ∈ family I D n a b := List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨R,(Grid.Maximum.guessed I radius).1,List.mem_map.mpr ⟨h,hm,rfl⟩⟩))
  have pn : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) sufficient
  have ok : Sound I a b g := Labelled.sound I (valid.compile I pn pos)
  have sc : Scale g n (excess I a b o) h :=
    ⟨(tick_spec pn pos).2,.inr rfl,Rat.le_trans le
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr sufficient) pos)⟩
  obtain ⟨v,hv,es,sel,gain,budget⟩ :=
    combine s ss initial chain (fun v m => (stages v m).priced)
  have info := stages v hv
  have all : cost es ≤ limit n h := by
    have := sc.fits
    change 2 * excess I a b o ≤ limit n h at this
    have guard := margin_pays ok.scale sc margin (Nat.zero_le (2*n))
    unfold reserve at budget
    grind
  obtain ⟨p,run,dest,steps,credit,len⟩ := info.joins.run sel (valid.nonneg I) all
    _ _ _ info.count (Run.init (g := g)) rfl
  rw [List.append_nil] at run
  change p.credit = 0 + score es at credit
  change p.cost = 0 + cost es at len
  simp only [start,Nat.zero_add] at steps
  have rate := margin_pays ok.scale sc margin (show p.steps ≤ 2*n by rw [steps]; exact info.count)
  have total : p.cost + (p.steps : Rat)*g.unit ≤ 2 * excess I a b o := by
    unfold reserve at budget
    grind
  obtain ⟨w,hw,hg,hc⟩ := transfer I ok o p run dest (by grind) total sc.fits
  exact ⟨w,List.mem_flatMap.mpr ⟨g,member,hw⟩,hg,hc⟩

end Orienteering.Program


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


def networks (I : Instance V) [DecidableEq V] (choose : Rat → Config) : Program.Builder V :=
  fun a b R => if 0 < R then (((choose R).draft I a b R).makeBook I a b).network I a b else ⟨0,[]⟩

/-- One executable family for all endpoint pairs and all comparison paths.
A long segment in any one strip suffices for the whole comparison. -/
theorem listed {choose : Rat → Config}
    (ok : Parameters (choose R) R)
    (nd : (route a z' o).Nodup)
    (radius : Grid.Maximum I a (Grid.pairs (route a z' o)) R)
    (hit : Contains I a R (choose R) (route a z' o)) :
    ∃ w ∈ walks (Program.family I (networks I choose) (Grid.size I)) a z',
      reward I a z' o ≤ reward I a z' w ∧ excess I a z' w ≤ 2*excess I a z' o := by
  apply Program.from_decomposition (D := networks I choose) (Nat.le_refl _) nd radius
  rw [networks,if_pos ok.pos]
  exact Config.decomposition ok nd radius.bound hit

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
