import Orienteering.LandmarkBreak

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


omit [DecidableEq V] in
theorem muted_small (sm : Strip.Small I a R vs) (p : V → Bool) :
    Strip.Small (Cuts.muted I p) a R vs := by
  induction vs with
  | nil => trivial
  | cons z vs ih =>
    cases vs with
    | nil => trivial
    | cons k ks => exact ⟨sm.1,ih sm.2⟩

include pw in
theorem muted_strip (lo hi : List V) :
    WithinStrip (localRewards I a x y R lo hi) a R x y zs :=
  ⟨pw.once,pw.limited,muted_small pw.small _⟩

include par pw long seg in
theorem dichotomy (lo hi : List V) :
    let J := localRewards I a x y R lo hi
    BreakAt c I a x y R zs u v xs ∨
    ∃ p ∈ c.walks J x y, reward J x y zs ≤ reward J x y p ∧
      length I x y p + 900000000*(500*c.width) ≤ 2*length I x y zs - I.d x y := by
  intro J
  obtain ⟨t,large,heavy⟩ := long.sample
  have nn := Rat.le_of_lt par.pos
  obtain ⟨ps,mp,marks,mm,keep,h⟩ :=
    prepared (muted_strip pw lo hi) seg.sublist (preserve_edges seg) nn par.wp par.wide
      long.central par.huge par.many large heavy 0 1
  let g : Guess V := ⟨u,v,ps,marks⟩
  have mem : g ∈ guesses I c.k := guessed.mpr ⟨mp,mm⟩
  obtain ⟨sizes,ch,sampled⟩ := h (terminals x y) (by simp [terminals]) (by simp [terminals])
    (terminals_on x y zs)
  have sample : Sampled (g.data c J x) (g.taskOf c x y) xs zs ch := sampled
  have mesh := Config.mesh_for (I := J) par.wp (g := g) mem x y
  let p := Cuts.eraseAtEnds I a x y R lo hi
  have here : job (Cuts.muted (g.data c J x) p) (g.taskOf c x y).activeSet ∈
      g.coreJobs c I a x y R := by
    unfold J p
    rw [Guess.erase_data]
    exact .head _
  have near := Guess.close (g := g) (I := I) (c := c) (x := x) (y := y)
    nn (keep x (.head _)) (keep y (by simp [route])) a lo hi
  have rn : 0 ≤ 50*R := by grind
  rcases split sample mesh rn near here
    (g.larger c I a x y (Cuts.available I a x y R lo hi) R _) with cut | out
  · left
    unfold J at cut
    rw [Guess.erase_data] at cut
    exact with_break long seg (g := g) (lo := lo) (hi := hi) mem rfl keep cut
  have paid : Funded (g.data c J x) (g.taskOf c x y) zs (c.jobs J x y) (extent J c.width)
      (c.step J.vertices.length) (50*R) (c.ticks J.vertices.length) (allBound c.n c.k I.vertices.length) :=
    coherent sample mesh sizes out sample.geometry rn
  obtain ⟨o,raw,prize,len⟩ :=
    Funded.restored (g := g) (c := c) (I := J) (x := x) (y := y) paid keep mesh sizes (margin par I)
  right
  refine ⟨o,List.mem_flatMap.mpr ⟨g,mem,raw⟩,prize,?_⟩
  unfold J localRewards at len
  rw [muted_length,muted_length] at len
  exact len

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
