import Orienteering.BinaryRenew

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}
variable {F : Fees V} {g₀ : V × V → Rat}
variable {Y : TablesForFlow V} {N : Nat}
variable {K : Rat} {ps : Discount.Prices V} {st : Block V × Rat}
variable {cs ds : List (Price V)} {pr : Price V}
open Discount.Recovery (Table)
variable {price : V × V → Eval Fraction} {paths : List (List (V × V))}
    {col : Table V} {target src : V}

def ArcEval (b c : Nat) (price : V × V → Eval Fraction) (g : V × V → Rat) :=
  ∀ e, Holds b (price e).out (g e) ∧ (price e).work ≤ c

def better (b n : Nat) (price : V × V → Eval Fraction) (es us : List (V × V)) :=
  let w := (b+1)*(n+1)
  let a := total w price es
  let d := total w price us
  let z := atMost (w+1) a.out d.out
  (⟨if z.out then es else us,a.work+d.work+z.work+6⟩ : Eval _)

def betterCost (b c n : Nat) :=
  let w := (b+1)*(n+1)
  sumCost w (n+1) c+sumCost w (n+1) c+lessCost (w+1)+8

omit [DecidableEq V] in
theorem better_spec (d : ArcEval b c price g₀) (h : es.length ≤ n+1) (l : us.length ≤ n+1) :
    (better b n price es us).out = Discount.better g₀ es us ∧
    (better b n price es us).work ≤ betterCost b c n := by
  obtain ⟨x,a⟩ := fixed_sum d h
  obtain ⟨y,v⟩ := fixed_sum d l
  simp only [better,Discount.better,Discount.weighs,x.le y]
  refine ⟨trivial,?_⟩
  simp only [betterCost,atMost,less_work]
  omega

def choose (b n : Nat) (price : V × V → Eval Fraction) (es : List (V × V)) :
    List (List (V × V)) → Eval (List (V × V))
  | [] => ⟨es,1⟩
  | p::ps =>
    let z := choose b n price es ps
    let u := better b n price p z.out
    ⟨u.out,z.work+u.work+4⟩

def chooseCost (b c n m : Nat) := m*(betterCost b c n+4)+1

omit [DecidableEq V] in
theorem choose_spec (d : ArcEval b c price g₀) (h : es.length ≤ n+1)
    (l : ∀ p ∈ paths, p.length ≤ n+1) (u : paths.length ≤ m) :
    (choose b n price es paths).out = Discount.choose g₀ es paths ∧
    (choose b n price es paths).work ≤ chooseCost b c n m := by
  induction paths generalizing m with
  | nil => exact ⟨rfl,by simp [choose,chooseCost]⟩
  | cons p ps ih =>
    cases m with
    | zero => simp at u
    | succ m =>
      obtain ⟨le,rest⟩ := List.forall_mem_cons.mp l
      obtain ⟨e,y⟩ := ih rest (Nat.le_of_succ_le_succ u)
      have len : (Discount.choose g₀ es ps).length ≤ n+1 := by
        rcases (Discount.choice (es := es) (ps := ps) (cost := g₀)).1 with z|z
        · rw [z]; exact h
        · exact rest _ z
      obtain ⟨eq,f⟩ := better_spec d le len
      simp only [choose,Discount.choose,e,eq,chooseCost,Nat.succ_mul m,true_and]
      unfold chooseCost at y
      omega

end Flow

end Orienteering.Binary
