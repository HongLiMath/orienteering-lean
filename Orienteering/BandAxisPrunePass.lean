import Orienteering.BandAxisFrameRules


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




def safeRules (es : Pairs V) (fs : List (Frame V)) (j : Nat) (pin : Option V) :=
  let a := frameRules es fs j []
  let z := match pin with
    | none => (⟨a.out,1⟩ : Result _)
    | some v => selectAll (fun p => ⟨!p v,j+2⟩) a.out
  charged a.work z

def pass (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (es : Pairs V) (pin : Option V) :=
  let a := safeRules es fs j pin
  let z := pruneAt I b fs s j xs a.out
  (⟨z.out,a.work+z.work+3⟩ : Result _)

theorem pass_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (es : Pairs V) (pin : Option V) :
    let flags := match pin with
      | none => rules es fs
      | some v => Wood.protecting (rules es fs) v
    (pass I b fs s j xs es pin).out =
      ((finish I b.H fs).survivors flags xs,Wood.plan I (finish I b.H fs)
        (blockList I fs s) flags xs) := by
  cases pin <;> simp only [pass,prune_eq,safeRules,charged,bare_eq,select_out,Wood.protecting]

def passCost (n j : Nat) :=
  ruleCost n j+spanWork n (j+2)+4+pruneCost n j+3

theorem pass_le (w : ForestSize I b fs n) (hx : xs.length ≤ n) (len : es.length ≤ n)
    (s : State V) (j : Nat) (pin : Option V) :
    let a := pass I b fs s j xs es pin
    a.out.1.length ≤ n ∧ a.out.2.length ≤ n ∧ a.work ≤ passCost n j := by
  have t := bare_le len w.frames j
  have h : (safeRules es fs j pin).out.length ≤ n ∧
      (safeRules es fs j pin).work ≤ ruleCost n j+spanWork n (j+2)+4 := by
    cases pin with
    | none => exact ⟨t.2,Nat.add_le_add_right (Nat.add_le_add t.1
        (Nat.le_add_left 1 (n*(j+2+5)))) _⟩
    | some v =>
      refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add t.1
        (select_work (g := fun p : V → Bool => ⟨!p v,j+2⟩) t.2 (fun _ => Nat.le_refl (j+2)))) _⟩
      simp only [safeRules,charged,select_out]
      exact Nat.le_trans (List.length_filter_le ..) t.2
  have u := prune_le w hx h.1 s j
  exact ⟨u.1,u.2.1,Nat.add_le_add_right (Nat.add_le_add h.2 u.2.2) _⟩

theorem pass_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => passCost (f N) (g N) :=
  ((((rule_poly p q).plus (span_poly p (q.plus (constant 2)))).plus
    (constant 4)).plus (prune_poly p q)).plus (constant 3)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
