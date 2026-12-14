import Orienteering.Potential

/-! The reversal lower bound for any nonnegative rational flow, including
split flow and circulations. Only pointwise balance is required. -/
namespace Orienteering.Transport
open DP
variable {V A : Type}

/-- An occurrence of an oriented edge with its flow. -/
structure Edge (V : Type) where
  src : V
  dst : V
  amount : Rat

def volume (I : Instance V) := total (fun e : Edge V => e.amount * I.d e.src e.dst)
def net (es : List (Edge V)) (q : V → Rat) :=
  total (fun e => e.amount * (q e.dst - q e.src)) es
def demand (l r : V) (zs : List (V × V)) (q : V → Rat) :=
  q r - q l + 2 * total (fun z => q z.1 - q z.2) zs

def dot (x : V) [DecidableEq V] (v : V) : Rat := if v = x then 1 else 0
def Balance [DecidableEq V] (l r : V) (zs : List (V × V)) (es : List (Edge V)) :=
  ∀ v, net es (dot v) = demand l r zs (dot v)

theorem sum_linear (xs : List A) (f g k : A → Rat) (c : Rat)
    (h : ∀ x, f x = c * g x + k x) :
    total f xs = c * total g xs + total k xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    rw [total,total,total,h x,ih]
    grind

theorem combine {l r : V} {zs : List (V × V)} {es : List (Edge V)} {p q : V → Rat}
    (hp : net es p = demand l r zs p) (hq : net es q = demand l r zs q) (c : Rat) :
    net es (fun x => c * p x + q x) = demand l r zs (fun x => c * p x + q x) := by
  unfold net demand at *
  rw [sum_linear es _ (fun e => e.amount * (p e.dst - p e.src))
      (fun e => e.amount * (q e.dst - q e.src)) c (by intro e; grind),
    sum_linear zs _ (fun z => p z.1 - p z.2) (fun z => q z.1 - q z.2)
      c (by intro z; grind),hp,hq]
  grind

theorem zeros (xs : List A) (f : A → Rat) (h : ∀ x, f x = 0) : total f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,h x,ih,Rat.zero_add]

variable (I : Instance V) [DecidableEq V] {l r : V} {zs : List (V × V)} {es : List (Edge V)}

include I in
theorem Balance.test (h : Balance l r zs es) (q : V → Rat) :
    net es q = demand l r zs q := by
  suffices ∀ (xs : List V), (∀ x, x ∉ xs → q x = 0) → net es q = demand l r zs q from
    this I.vertices (fun x hx => (hx (I.complete x)).elim)
  intro xs
  induction xs generalizing q with
  | nil =>
    intro zero
    have z (x : V) := zero x (List.not_mem_nil)
    unfold net demand
    rw [zeros es _ (by intro e; rw [z,z]; grind),zeros zs _ (by intro w; rw [z,z]; grind),
      z r,z l]
    grind
  | cons x xs ih =>
    intro zero
    let k := fun y => q y - q x * dot x y
    have kz : ∀ y, y ∉ xs → k y = 0 := by
      intro y hy
      by_cases eq : y = x
      · simp only [k,dot,eq,if_true]; grind
      · have := zero y (by simp [eq,hy])
        simp only [k,dot,if_neg eq]; grind
    have add := combine (h x) (ih k kz) (q x)
    have eq : (fun y => q x * dot x y + k y) = q := by funext y; unfold k; grind
    rw [eq] at add
    exact add

omit [DecidableEq V] in
theorem dual (q : V → Rat) (lip : ∀ x y, q y - q x ≤ I.d x y)
    (pos : ∀ e ∈ es, 0 ≤ e.amount) : net es q ≤ volume I es := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    obtain ⟨nonneg,tail⟩ := List.forall_mem_cons.mp pos
    have := Rat.mul_le_mul_of_nonneg_left (lip e.src e.dst) nonneg
    specialize ih tail
    change e.amount * (q e.dst - q e.src) + net es q ≤ e.amount * I.d e.src e.dst + volume I es
    grind

omit [DecidableEq V] in
theorem tight_sum (q : V → Rat) (h : ∀ z ∈ zs, q z.1 - q z.2 = I.d z.1 z.2) :
    total (fun z => q z.1 - q z.2) zs = span I zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨hz,hs⟩ := List.forall_mem_cons.mp h
    change q z.1 - q z.2 + _ = I.d z.1 z.2 + span I zs
    rw [hz,ih hs]

omit [DecidableEq V] in
theorem discount (a : V) (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2) :
    dropSum I a zs = span I zs - reverseGain I a zs ∧
    span I zs ≤ 2 * (span I zs + reverseGain I a zs) := by
  unfold dropSum span reverseGain
  induction zs with
  | nil => simp only [total]; grind
  | cons z zs ih =>
    obtain ⟨hz,hs⟩ := List.forall_mem_cons.mp dev
    specialize ih hs
    simp only [total,dropAt]
    grind

/-- The two assertions of the reversal lemma, with no rounding of flows. -/
theorem reversal (a : V) (R : Rat) (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R)
    (sep : Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2)
    (pos : ∀ e ∈ es, 0 ≤ e.amount) (bal : Balance l r zs es) :
    I.d a r - I.d a l + (span I zs + reverseGain I a zs) ≤ volume I es ∧
    2 * (I.d a r - I.d a l) + span I zs ≤ 2 * volume I es := by
  obtain ⟨q,p⟩ := potential I a R zs sizes sep
  have cost := dual I q p.lip pos
  rw [Balance.test I bal q,demand,tight_sum I q p.tight] at cost
  have := p.lower r
  have := p.upper l
  have := discount I a dev
  grind

end Orienteering.Transport
