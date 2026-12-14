import Orienteering.BandAxisOrdered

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


omit [DecidableEq V] in
theorem connector (tr : Trail x y es)
    (eq : chain x es = (l++[u])++v::r) :
    ∃ fs gs, es = fs++(u,v)::gs ∧ chain x fs = l++[u] ∧ chain v gs = v::r := by
  induction l generalizing x es with
  | nil =>
    cases tr with
    | nil => simp [Carve.chain] at eq
    | @cons z x y es tr =>
      simp only [Carve.chain,List.map_cons,List.nil_append,List.singleton_append,
        List.cons.injEq] at eq
      obtain ⟨rfl,rfl,e⟩ := eq
      exact ⟨[],es,rfl,rfl,congrArg (_::·) e⟩
  | cons w l ih =>
    cases tr with
    | nil =>
      have n := congrArg List.length eq
      simp [Carve.chain] at n
    | @cons z x y es tr =>
      change x :: chain z es = w :: ((l++[u])++v::r) at eq
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨fs,gs,rfl,h,k⟩ := ih tr e
      exact ⟨(x,z)::fs,gs,rfl,congrArg (x::·) h,k⟩

omit [DecidableEq V] in
theorem connector_side (m : es ++ ds = fs ++ e::gs) :
    (∃ ts, es = fs ++ e::ts ∧ gs = ts ++ ds) ∨
    (∃ ts, ds = ts ++ e::gs ∧ fs = es ++ ts) := by
  rcases List.append_eq_append_iff.mp m with ⟨ts,a,b⟩|⟨ts,a,b⟩
  · exact .inr ⟨_,b,a⟩
  cases ts with
  | nil => exact .inr ⟨[],b.symm,by simp at a; simp [a]⟩
  | cons z ts =>
    rw [List.cons_append] at b
    obtain ⟨rfl,k⟩ := List.cons.inj b
    exact .inl ⟨ts,a,k⟩

omit [DecidableEq V] in
theorem cut_trail (tr : Trail x y (fs++(u,v)::gs)) : Trail x u fs ∧ Trail v y gs := by
  induction fs generalizing x with
  | nil =>
    cases tr with
    | cons t => exact ⟨.nil _,t⟩
  | cons e fs ih =>
    rw [List.cons_append] at tr
    cases tr with
    | cons t => exact ⟨.cons (ih t).1,(ih t).2⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
