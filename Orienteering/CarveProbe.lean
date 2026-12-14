import Orienteering.CarveProposals

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


/-- Count the two ball tests at each point for every radius actually
tried, with the same early stopping rule as List.find?. -/
def inspect (I : Instance V) (h : Rat) (x : V) (xs : List V) (D : Nat) :
    List Nat → Option Nat × Nat
  | [] => (none,0)
  | i::is =>
    if crowd I h x xs D i then (some i,2*xs.length)
    else
      let ans := inspect I h x xs D is
      (ans.1,2*xs.length + ans.2)

theorem inspected (I : Instance V) (h : Rat) (x : V) (xs : List V) (D : Nat) (is : List Nat) :
    (inspect I h x xs D is).1 = is.find? (crowd I h x xs D) ∧
    (inspect I h x xs D is).2 ≤ is.length*(2*xs.length) := by
  induction is with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i is ih =>
    rw [inspect,List.find?_cons,List.length_cons,Nat.succ_mul is.length]
    cases eq : crowd I h x xs D i with
    | true => exact ⟨rfl,Nat.le_add_left _ _⟩
    | false => exact ⟨ih.1,by
      change 2*xs.length + (inspect I h x xs D is).2 ≤ _
      have := ih.2
      omega⟩

def run (I : Instance V) (h : Rat) (D L : Nat) : Nat → List V → List (List V) × Nat
  | 0, _ | _+1, [] => ([],0)
  | n+1, x::ys =>
    let scan := inspect I h x (x::ys) D (List.range (layers D L))
    let i := scan.1.getD 0
    let tail := run I h D L n (outside I h x (x::ys) (i+1))
    (ball I h x (x::ys) i::tail.1,scan.2 + 2*(x::ys).length + tail.2)

def probes (D L M : Nat) := M*(layers D L*(2*M)+2*M)

theorem run_spec (I : Instance V) (h : Rat) (D L : Nat) {M : Nat}
    (len : xs.length ≤ M) (n : Nat) :
    (run I h D L n xs).1 = pack I h D L n xs ∧
    (run I h D L n xs).2 ≤ n*(layers D L*(2*M)+2*M) := by
  induction n generalizing xs with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨rfl,Nat.zero_le _⟩
    | cons x ys =>
      obtain ⟨eq,hi⟩ := inspected I h x (x::ys) D (List.range (layers D L))
      rw [List.length_range] at hi
      let i := pick I h x (x::ys) D L
      have few : (outside I h x (x::ys) (i+1)).length ≤ M :=
        Nat.le_trans (List.length_filter_le _ _) len
      obtain ⟨exactly,less⟩ := ih few
      have top := Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 len))
      rw [run,pack,Nat.succ_mul n,eq]
      exact ⟨congrArg (List.cons _) exactly,by
        dsimp only
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add top (Nat.mul_le_mul_left 2 len)) less)
          (Nat.le_of_eq (Nat.add_comm _ _))⟩

end Orienteering.Discount.Carve
