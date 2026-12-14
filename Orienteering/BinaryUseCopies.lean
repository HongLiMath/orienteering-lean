import Orienteering.BinaryBatches

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}

open Program.Parallel (arc)
variable {other : Program.Network V} {Y : Net V} {t₀ : Nat}
    {D₁ D₂ : Eval (Net V)}

variable {S : Tables (Node V (stepsize σ))}

variable {J₀ : Tables (Node V (stepsize Calibration.choice))}
    {inputs : List Fraction} {prices : List Rat}
    {nets : List (Program.Network V)} {copies₀ : List (Net V)}


theorem paired_many {X Y U W : Type} {P : X → Y → Prop} {Q : U → W → Prop}
    {xs : List X} {ys : List Y} {f : X → Eval (List U)} {g : Y → List W}
    (a : Paired P xs ys) (l : ys.length ≤ n)
    (h : ∀ x y, y ∈ ys → P x y →
      Paired Q (f x).out (g y) ∧ (f x).work ≤ m ∧ (g y).length ≤ k) :
    Paired Q (many f xs).out (ys.flatMap g) ∧ (many f xs).work ≤ manyCost n m k := by
  have aux : Paired Q (many f xs).out (ys.flatMap g) ∧
      (many f xs).work ≤ manyCost ys.length m k := by
    clear l
    induction a with
    | nil => exact ⟨.nil,by simp [many,manyCost]⟩
    | @cons x y xs ys d _ ih =>
      obtain ⟨p,w,u⟩ := h x y List.mem_cons_self d
      obtain ⟨q,v⟩ := ih (fun a b t => h a b (List.mem_cons_of_mem _ t))
      refine ⟨p.append q,?_⟩
      simp only [many,manyCost,p.length,List.length_cons,Nat.succ_mul ys.length]
      unfold manyCost at v
      omega
  exact ⟨aux.1,Nat.le_trans aux.2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)⟩

def useCopies (k n : Nat) (inputs : List Fraction) (zs : List (Net V)) :=
  many (fun z => visit (fun p => compile k n p z) inputs) zs

omit [DecidableEq V] in
theorem use_copies (a : Paired (NetworkCopy k) copies₀ nets)
    (h : ∀ net ∈ nets, net.arcs.length ≤ m) (l : nets.length ≤ K)
    (d : Paired (Holds b) inputs prices) (len : prices.length ≤ H)
    (w : Program.columns n + tickBits n b ≤ k) :
    Paired (Copy k) (useCopies k n inputs copies₀).out
      (nets.flatMap fun z => prices.map (Program.compile z n)) ∧
    (useCopies k n inputs copies₀).work ≤ radiiCost k n m H K := by
  apply paired_many (k := H) (m := perCost k n m H) a l
  intro x y v p
  obtain ⟨z,r⟩ := compile_scales p d w (h y v) len
  exact ⟨z,Nat.le_trans r (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)),
    Nat.le_trans (Nat.le_of_eq (List.length_map ..)) len⟩

end Orienteering.Binary
