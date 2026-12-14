import Orienteering.BandAxisExtend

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

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


/-- Any edge outside the protected list can be removed. Each surviving
window retains its size bound, plan and comparison path. -/
theorem Sequence.bisect (s : Sequence c I a g x y es ps ds n)
    (eq : es = fs ++ (u,v)::gs) (free : (u,v) ∉ ds) :
    ∃ ps₁ ps₂ ds₁ ds₂ n₁ n₂, Halves c I a g x u v y fs gs ps n ps₁ ps₂ ds₁ ds₂ n₁ n₂ ∧ ds = ds₁ ++ ds₂ := by
  induction s generalizing fs gs with
  | done => simp at eq
  | @gap x z y left right ps ds n tr ne s ih =>
    rcases connector_side eq with ⟨ts,h,rfl⟩|⟨ts,h,rfl⟩
    · rw [h] at tr
      exact ⟨_,_,_,_,_,_,inside_gap tr s,rfl⟩
    obtain ⟨_,_,_,_,_,_,parts,de⟩ := ih h free
    exact ⟨_,_,_,_,_,_,parts.gap tr ne,de⟩
  | @win x z y h qs left right ps ds M n w sep s ih =>
    rcases connector_side eq with ⟨ts,e,_⟩|⟨ts,e,rfl⟩
    · exact False.elim (free (List.mem_append.mpr (.inl
        (by rw [e]; exact List.mem_append.mpr (.inr (.head _))))))
    obtain ⟨_,_,_,_,_,_,parts,de⟩ := ih e (fun m => free (List.mem_append.mpr (.inr m)))
    exact ⟨_,_,_,_,_,_,parts.win w sep,by rw [de,List.append_assoc]⟩

theorem Sequence.cut (s : Sequence c I a g x y es ps ds n)
    (eq : chain x es = (l++[u])++v::r) (safe : ∀ e ∈ ds, φ e.1 = φ e.2)
    (cross : φ v ≠ φ u) :
    ∃ fs gs ps₁ ps₂ ds₁ ds₂ n₁ n₂,
      chain x fs = l++[u] ∧ chain v gs = v::r ∧
      Halves c I a g x u v y fs gs ps n ps₁ ps₂ ds₁ ds₂ n₁ n₂ ∧ ds = ds₁ ++ ds₂ := by
  obtain ⟨fs,gs,split,left,right⟩ := connector s.path.1 eq
  obtain ⟨_,_,_,_,_,_,h⟩ := s.bisect split (fun m => cross (safe _ m).symm)
  exact ⟨fs,gs,_,_,_,_,_,_,left,right,h⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
