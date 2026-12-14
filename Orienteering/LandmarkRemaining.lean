import Orienteering.LandmarkNetworkWork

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


/-- Exactly the conclusion of Program.Records for a given comparison. -/
def AtPath (I : Instance V) [DecidableEq V] (D : Program.Builder V)
    (a b : V) (o : List V) (R : Rat) :=
  (∃ l, Program.Valid I a b (D a b R) l) ∧
    ∃ s ss, s.price = 0 ∧ DP.Chain (reward I a b o) (DP.lo s.slots) (s :: ss) ∧
      ∀ v ∈ s::ss, Program.StageProof I (D a b R) (Grid.size I) (reward I a b o)
        (excess I a b o) (Grid.connectors I a R a b o) R v

theorem records_at {choose : Rat → Config} (ok : Parameters (choose R) R)
    (nd : (route a z' o).Nodup)
    (lim : Strip.Limited I a R (route a z' o))
    (hit : Contains I a R (choose R) (route a z' o)) :
    AtPath I (networks I choose) a z' o R := by
  obtain ⟨labels,valid,js,limit,η,m,ε,cols,path,coh,eq,nn,room,count⟩ :=
    Config.decomposition ok nd lim hit
  unfold AtPath
  rw [networks,if_pos ok.pos]
  exact ⟨⟨labels,valid⟩,build_records path coh eq nn room count⟩

theorem samples_or_records (q d : Nat) (nd : (route a z' o).Nodup)
    (radius : Grid.Maximum I a (Grid.pairs (route a z' o)) R) :
    AllLight I a R q d (route a z' o) ∨ AtPath I (networks I (settingFor q d)) a z' o R := by
  have pos := (Grid.Maximum.guessed I radius).2
  exact (segment_choice q d pos radius.bound).imp_right
    (records_at (choose := settingFor q d) (settings q d pos) nd radius.bound)

/-- The remaining list generator can be built separately. Neither list is
allowed to depend on the comparison path or on which case occurs. -/
def together (I : Instance V) [DecidableEq V] (q d : Nat) (L : Lists V) : Lists V :=
  fun x y => walks (Program.family I (networks I (settingFor q d)) (Grid.size I)) x y ++ L x y

theorem reduction (q d : Nat) (L : Lists V) (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (light : ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
      ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R → AllLight I a R q d (route a b o) →
        ∃ w ∈ L a b, reward I a b o ≤ reward I a b w ∧ excess I a b w ≤ 2*excess I a b o) :
    Covers I (together I q d L) := by
  intro a b ne o simple
  by_cases inc : Grid.Forward I a a b o
  · obtain ⟨g,member,⟨l,lab⟩,witness⟩ := Grid.increasing I a b o simple inc
    obtain ⟨w,m,gain,cost⟩ := list_of_witness I (Labelled.sound I lab) witness
    exact ⟨w,List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨g,List.mem_append.mpr (.inl member),m⟩)),gain,cost⟩
  rcases Grid.pick_radius I a (Grid.pairs (route a b o)) with no | ⟨R,radius⟩
  · exact (inc (Grid.no_deviation I metric a a b o simple no)).elim
  rcases samples_or_walk q d simple radius with small | ⟨w,m,h⟩
  · obtain ⟨w,m,h⟩ := light a b ne o simple inc R radius small
    exact ⟨w,List.mem_append.mpr (.inr m),h⟩
  exact ⟨w,List.mem_append.mpr (.inl m),h⟩

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
