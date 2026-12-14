import Orienteering.BandPrefixHeavy

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

/- Read the trace until the first vertex of the prescribed list
disappears. Its preceding view still contains the entire list. -/
omit [DecidableEq V] in
theorem first_loss {P : Prune.Region V → V → Prop} {U Z : Prune.Region V}
    {ls : List (Prune.Region V × V)} (h : Prune.Trace P U Z ls)
    (haveAll : ∀ w ∈ zs, U w) (miss : ¬ ∀ w ∈ zs, Z w) :
    ∃ j ∈ ls, j.2 ∈ zs ∧ (∀ w ∈ zs, j.1 w) ∧ (∀ w, j.1 w → U w) ∧ ¬ Z j.2 := by
  induction h with
  | stop => contradiction
  | @del U Z v xs live step rem ih =>
    have subset : ∀ w, Z w → rest U (one v) w := by
      clear ih miss haveAll step live
      generalize eq : rest U (one v) = T at rem ⊢
      clear eq
      induction rem with
      | stop => exact fun _ h => h
      | del _ _ _ k => exact fun w h => (k w h).1
    by_cases first : v ∈ zs
    · exact ⟨(U,v),.head _,first,haveAll,fun _ m => m,fun m => (subset v m).2 rfl⟩
    have still : ∀ w ∈ zs, rest U (one v) w := by
      intro w mw
      exact ⟨haveAll w mw,by change w ≠ v; rintro rfl; contradiction⟩
    obtain ⟨j,m,gain,all,sub,no⟩ := ih still miss
    exact ⟨j,.tail _ m,gain,all,fun w h => (sub w h).1,no⟩

theorem targeted (mv : Insert J A F G u v) (fixed : A x) (y : V) (pos : 0 ≤ l)
    (all : zs ⊆ promoted J F G (Growth.run J A l).periods)
    (gap : ¬ zs ⊆ Growth.Completion.keep J F (Growth.run J A l).periods) :
    ∃ d ∈ views J x y A l F G, d.2 ∈ zs ∧ zs ⊆ d.1 ∧
      d.1 ⊆ promoted J F G (Growth.run J A l).periods ∧
      d.2 ∉ Growth.Completion.keep J F (Growth.run J A l).periods := by
  have hist := (record J A pos).1
  have ord := (mv.promote hist fixed (Growth.connected J pos fixed)).2
  obtain ⟨⟨U,z⟩,mem,m,cov,sub,no⟩ :=
    first_loss (zs:=zs) ord.trace (fun _ h => all h) (fun h => gap (fun {_} k => h _ k))
  rw [← Wood.views_eq] at mem
  obtain ⟨⟨ys,w⟩,here,eq⟩ := List.mem_map.mp mem
  cases eq
  exact ⟨(ys,w),here,m,fun {_} h => cov _ h,fun {_} h => sub _ h,no⟩

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
