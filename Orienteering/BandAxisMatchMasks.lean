import Orienteering.BandAxisExpansions


namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}

open Wood.Measure

open Virtual
variable {flags levels : List (V → Bool)} {predicate : V → Bool}
  {r₀ : Growth.Record V} {f₀ f' : Wood V} {pair₀ : Pairs V × Pairs V}




def checkSome (g : F → Result Bool) (xs : List F) :=
  let z := selectAll g xs
  (⟨!z.out.isEmpty,z.work+2⟩ : Result Bool)

theorem some_eq (g : F → Result Bool) (xs : List F) :
    (checkSome g xs).out = xs.any (fun x => (g x).out) := by
  simp only [checkSome,select_out]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (g x).out <;> simp [h,ih]

theorem some_le (len : ds₁.length ≤ n) (w : ∀ x, (f₁ x).work ≤ k) :
    (checkSome f₁ ds₁).work ≤ spanWork n k+2 :=
  Nat.add_le_add_right (select_work len w) 2

def sharedBlocks (I : Instance V) (j : Nat) (flags levels : List (V → Bool)) :=
  selectAll (fun p : V → Bool => checkSome (fun b : V → Bool =>
    checkAll (fun v => ⟨b v == p v,2*j+4⟩) I.vertices) levels) flags

omit [DecidableEq V] in
theorem shared_blocks_eq (I : Instance V) (j : Nat) (flags levels : List (V → Bool)) :
    (sharedBlocks I j flags levels).out = flags.filter (matchMask I levels) := by
  simp only [sharedBlocks,select_out,some_eq,check_out]
  rfl

def sharedRate (n j : Nat) := spanWork n (maskWork n j+2)

omit [DecidableEq V] in
theorem shared_blocks_le (hi : I.vertices.length ≤ n) (a : flags.length ≤ n)
    (b : levels.length ≤ n) (j : Nat) :
    (sharedBlocks I j flags levels).work ≤ sharedRate n j ∧
      (sharedBlocks I j flags levels).out.length ≤ n := by
  refine ⟨?_,by rw [shared_blocks_eq]; exact Nat.le_trans (List.length_filter_le ..) a⟩
  unfold sharedBlocks sharedRate maskWork
  refine select_work a (fun p => ?_)
  apply some_le b
  exact fun _ => check_work hi (fun _ => Nat.le_refl (2*j+4))

theorem shared_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => sharedRate (f N) (g N) :=
  span_poly p ((mask_work_poly p q).plus (constant 2))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
