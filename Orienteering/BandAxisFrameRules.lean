import Orienteering.BandAxisPruning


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




def screen (es : Pairs V) (j : Nat) (flags : List (V → Bool)) :=
  selectAll (fun p => ⟨!(es.any fun e => p e.1 || p e.2),two es.length j⟩) flags

def frameRules (es : Pairs V) (fs : List (Frame V)) (j : Nat) (flags : List (V → Bool)) :=
  charged (10*(fs.length+es.length+1)) (screen es j (Growth.candidates fs ++ flags))

def ruleCost (n j : Nat) := 10*(n+n+1)+maskWork n j+4

theorem flags_eq (es : Pairs V) (fs : List (Frame V)) (j : Nat) (flags : List (V → Bool)) :
    (frameRules es fs j flags).out = Return.masks es fs flags := by
  simp only [frameRules,charged,screen,select_out,Return.masks]

theorem bare_eq (es : Pairs V) (fs : List (Frame V)) (j : Nat) :
    (frameRules es fs j []).out = rules es fs := by
  simp only [flags_eq,Return.masks,List.append_nil,Completion.rules]

omit [DecidableEq V] in
theorem screen_le (len : es.length ≤ n) (num : flags.length ≤ n) (j : Nat) :
    (screen es j flags).work ≤ maskWork n j ∧ (screen es j flags).out.length ≤ n := by
  refine ⟨select_work num (fun _ => two_le len j),?_⟩
  rw [screen,select_out]
  exact Nat.le_trans (List.length_filter_le ..) num

theorem flags_le (len : es.length ≤ n) (num : fs.length+flags.length ≤ n) (j : Nat) :
    (frameRules es fs j flags).work ≤ ruleCost n j ∧ (frameRules es fs j flags).out.length ≤ n := by
  have k : (Growth.candidates fs ++ flags).length ≤ n := by
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add_right (List.length_filterMap_le ..) _) num
  have a := screen_le len k j
  have d : fs.length ≤ n := Nat.le_trans (Nat.le_add_right ..) num
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.add_le_add d len))) a.1) _,a.2⟩

theorem bare_le (len : es.length ≤ n) (num : fs.length ≤ n) (j : Nat) :
    (frameRules es fs j []).work ≤ ruleCost n j ∧ (frameRules es fs j []).out.length ≤ n :=
  flags_le (fs := fs) (flags := []) len num j

theorem mask_work_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => maskWork (f N) (g N) :=
  span_poly p (span_poly p (((constant 2).times q).plus (constant 4)))

theorem rule_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => ruleCost (f N) (g N) :=
  (((constant 10).times ((p.plus p).plus (constant 1))).plus (mask_work_poly p q)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
