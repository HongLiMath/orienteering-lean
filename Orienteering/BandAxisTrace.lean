import Orienteering.BandAxisUnion

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {gs hs : List (Group V)} {as' bs' : Group V → Pairs V}
    {ds : Pairs V} {d₀ : Layout V}

/-- Each window has a witness in its own list of comparison steps.
The same anchor list is used for all of them. -/
inductive PartsFit (I : Instance V) (A : V → Bool) (Z : List V) (p : V → Rat)
    (g κ α : Rat) (n : Nat) : Layout V → Pairs V → Prop where
  | stop (x : V) (off : Rat) : PartsFit I A Z p g κ α n (.stop x off) []
  | gap {b : Gap.Slot V} {d ds} : b.r = Layout.start d →
      PartsFit I A Z p g κ α n d ds → PartsFit I A Z p g κ α n (.gap b d) ds
  | win {d : Layout V} {x jobs links qs es ds walks R m} :
      Carve.Service I g α κ n m x d.start qs es Z A jobs links walks →
      (∀ z ∈ qs, I.d z.1 z.2 ≤ R) →
      qs.Pairwise (fun z w => p w.1 + 3*R ≤ p z.1) →
      (∀ z ∈ qs, 2*(p z.2 - p z.1) < I.d z.1 z.2) →
      (∀ u ∈ jobs, ∀ v ∈ d.groups, Batch.Apart u v) →
      PartsFit I A Z p g κ α n d ds →
      PartsFit I A Z p g κ α n (.win x jobs links qs (some p) d) (es++ds)

theorem PartsFit.serve (a : V) (lip : ∀ x y, p y - p x ≤ I.d x y)
    (h : PartsFit I A anchors p g κ α n d es) :
    Fits I A anchors a d ∧ ∃ walks, Served I A anchors g κ α n d.groups es walks := by
  induction h with
  | stop x off => exact ⟨.stop _ _,_,Served.empty ..⟩
  | gap e _ ih => exact ⟨.gap e ih.1,ih.2⟩
  | win serv sz sep dev cross _ ih =>
    obtain ⟨fit,_,rest⟩ := ih
    have left : Served I A anchors g κ α n _ _ _ :=
      ⟨serv.localJobs,serv.apart,serv.skip,serv.applies,serv.margin,serv.inside⟩
    refine ⟨.win ?_ fit,left.join rest cross⟩
    exact ⟨fun e m => ⟨(serv.ends _ m).1,(serv.ends _ m).2.1⟩,serv.net,
      ⟨_,sz,sep⟩,dev,lip⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
