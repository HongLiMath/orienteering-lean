import Orienteering.CutGreedy
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}

variable {xs : List V} {ins outs : Pairs V}

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}

open Completion.Restricted Completion.Mix
variable {step : Frame V} {H : Pairs V}


def Nearby (I : Instance V) (t : Rat) (vs : List V) (z : V) :=
  ∃ v ∈ vs, I.d v z ≤ t

def Chains (I : Instance V) (t : Rat) (vs : List V) :=
  ∀ A : V → Bool, (∀ v ∈ vs, A v = true) →
    ∀ u ∈ vs, ∀ v ∈ vs, Together I A t u v

omit [DecidableEq V] in
theorem covers_sweep (nn : 0 ≤ t) (x : V) (xs : List V) :
    ∀ z ∈ x::xs, Nearby I t (x::nextSamples I t x xs) z := by
  induction xs generalizing x with
  | nil =>
    intro z m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,.head _,by rw [I.diag]; exact nn⟩
  | cons y ys ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,.head _,by rw [I.diag]; exact nn⟩
    rw [nextSamples]
    split
    · next h =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,.head _,h⟩
      exact ih x z (.tail _ m)
    obtain ⟨v,mem,d⟩ := ih y z m
    exact ⟨v,.tail _ mem,d⟩

omit [DecidableEq V] in
theorem chain_sweep (nn : 0 ≤ t) (short : Fine I t x xs) :
    Chains I t (x::nextSamples I t x xs) := by
  intro A inc u mu v mv
  have sub := ((greedy_order I t x xs).1.cons₂ x).subset
  have h := greedy_join (z := x) (by rw [I.diag]; exact nn) short (inc x (.head _))
    (fun z m => inc z (.tail _ m))
  exact (h u (sub mu)).symm.trans (h v (sub mv))

omit [DecidableEq V] in
theorem Chains.near (h : Chains I t vs) (pins : ∀ v ∈ vs, A v = true)
    (l : Nearby I t vs x) (r : Nearby I t vs y) :
    Together I A t x y := by
  obtain ⟨u,mu,du⟩ := l
  obtain ⟨v,mv,dv⟩ := r
  have left := Together.ball (pins u mu) du
  exact left.symm.trans ((h A pins u mu v mv).trans (.ball (pins v mv) dv))

omit [DecidableEq V] in
theorem Chains.covers (h : Chains I t vs) (pins : ∀ v ∈ vs, A v = true)
    (endpoints : ∀ e ∈ ins, Nearby I t vs e.1 ∧ Nearby I t vs e.2) :
    Covered I A t ins :=
  fun e m => h.near pins (endpoints e m).1 (endpoints e m).2

omit [DecidableEq V] in
theorem sample_dichotomy (nn : 0 ≤ t) (short : Fine I t x xs) (n : Nat) :
    ∃ vs ∈ words I.vertices (n+1), vs.Sublist (x::xs) ∧
      ((Chains I t vs ∧ ∀ z ∈ x::xs, Nearby I t vs z) ∨
        (vs.length = n+1 ∧ (n:Rat)*t ≤ Strip.along I.d vs)) := by
  let ls := nextSamples I t x xs
  obtain ⟨sub,sep⟩ := greedy_order I t x xs
  by_cases sz : ls.length ≤ n
  · exact ⟨x::ls,word_mem _ _ _ I.complete (Nat.succ_le_succ sz),sub.cons₂ x,
      .inl ⟨chain_sweep nn short,covers_sweep nn x xs⟩⟩
  have e : (ls.take n).length = n := by rw [List.length_take]; omega
  have low : ((ls.take n).length:Rat)*t ≤ Strip.along I.d (x::ls.take n) :=
    variation_lower (far_take sep n)
  rw [e] at low
  exact ⟨x::ls.take n,word_mem _ _ _ I.complete (by simp only [List.length_cons,e]; omega),
    ((List.take_sublist n ls).trans sub).cons₂ x,.inr ⟨by rw [List.length_cons,e],low⟩⟩

end

end Orienteering.Growth.Cuts
