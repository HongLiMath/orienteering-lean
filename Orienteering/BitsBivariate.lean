import Orienteering.BitsRequestPoly
namespace Orienteering.Bits

open Poly Growth Growth.Param Growth.Completion.Restricted.Series.Loops Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation Discount Refine
variable {N B L : Nat → Nat}

/-- Keep the number of vertices and the bound on input bit lengths as
separate variables until the last step. The maximum here is used only
in the proof, never by the algorithm. -/
def Bivariate (f : Nat → Nat → Nat) :=
  ∀ {n b : Nat → Nat}, Poly n → Poly b → Poly (fun i => f (n i) (b i))

def maximizing (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let r := maximizing g t
    if g r ≤ g (t+1) then t+1 else r

theorem maximizing_spec (g : Nat → Nat) (t : Nat) :
    maximizing g t ≤ t ∧ ∀ n ≤ t, g n ≤ g (maximizing g t) := by
  induction t with
  | zero => simp [maximizing]
  | succ t ih =>
    rw [maximizing]
    have left := ih.1
    constructor
    · split <;> omega
    · intro n le
      by_cases eq : n = t+1
      · rw [eq]; split <;> omega
      have h := ih.2 n (by omega)
      split <;> omega

theorem poly_below {f : Nat → Nat} (le : ∀ i, f i ≤ i) : Poly f :=
  ⟨1,1,fun i => by simpa using Nat.le_succ_of_le (le i)⟩

theorem Bivariate.uniform {f : Nat → Nat → Nat} (h : Bivariate f) :
    ∃ C d : Nat, ∀ n b, f n b ≤ C*(n+b+1)^d := by
  let g := fun t x => f x (t-x)
  let u := fun t => maximizing (g t) t
  have a : Poly u := poly_below fun t => (maximizing_spec (g t) t).1
  have z : Poly (fun t => t - u t) := poly_below fun t => Nat.sub_le ..
  obtain ⟨C,d,k⟩ := h a z
  refine ⟨C,d,fun n b => ?_⟩
  have e := (maximizing_spec (g (n+b)) (n+b)).2 n (Nat.le_add_right ..)
  have r : f n b ≤ f (u (n+b)) (n+b-u (n+b)) := by
    simpa only [g,Nat.add_sub_cancel_left] using e
  exact Nat.le_trans r (k (n+b))

end Orienteering.Bits
