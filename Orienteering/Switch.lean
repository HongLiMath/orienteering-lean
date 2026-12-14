import Orienteering.Table

/-! Section 9. Each slot is one interval or connector of a fixed comparison
path. Its menu is finite, and it is fixed before the residual quota is known.
All credits include permanent vertices. Thus the same permanent weight
cancels when the target is subtracted. -/
namespace Orienteering.DP

structure Slot (V : Type) where
  target : Rat
  base : Rat
  before : Arc V
  after : Arc V
  menu : List (Arc V)

variable {V : Type}

/-- c is the common 4λ. The only place where local interpolation is used
is the last clause. Menu.toLocal derives it from a finite sequence of jumps. -/
structure Local (c δ : Rat) (s : Slot V) : Prop where
  left : s.before ∈ s.menu
  right : s.after ∈ s.menu
  low : s.before.cost ≤ s.base + c * (s.before.credit - s.target)
  high : s.after.cost ≤ s.base + c * (s.after.credit - s.target)
  interpolate : ∀ x, s.before.credit < x → x ≤ s.after.credit →
    ∃ e ∈ s.menu, x ≤ e.credit ∧ e.cost ≤ s.base + c * (x - s.target) + δ

def total {A : Type} (f : A → Rat) : List A → Rat
  | [] => 0
  | a :: xs => f a + total f xs

abbrev lo (xs : List (Slot V)) := total (fun s => s.before.credit) xs
abbrev hi (xs : List (Slot V)) := total (fun s => s.after.credit) xs
abbrev target (xs : List (Slot V)) := total Slot.target xs
abbrev base (xs : List (Slot V)) := total Slot.base xs
abbrev score (es : List (Arc V)) := total Arc.credit es
abbrev cost (es : List (Arc V)) := total Arc.cost es

inductive Selection : List (Slot V) → List (Arc V) → Prop where
  | nil : Selection [] []
  | cons {s : Slot V} {e : Arc V} {ss es} :
      e ∈ s.menu → Selection ss es → Selection (s :: ss) (e :: es)

private theorem add_bounds (c x y a b w z u v δ ε : Rat)
    (h : w ≤ a + c * (x - u) + δ) (k : z ≤ b + c * (y - v) + ε) :
    w + z ≤ (a + b) + c * ((x + y) - (u + v)) + (δ + ε) := by
  have he : (a + b) + c * ((x + y) - (u + v)) + (δ + ε) =
      (a + c * (x - u) + δ) + (b + c * (y - v) + ε) := by grind
  rw [he]
  grind

theorem ordinary {c δ : Rat} (xs : List (Slot V))
    (h : ∀ s ∈ xs, Local c δ s)
    (f : Slot V → Arc V) (which : ∀ s, f s = s.before ∨ f s = s.after) :
    Selection xs (xs.map f) ∧
    score (xs.map f) = total (fun s => (f s).credit) xs ∧
    cost (xs.map f) ≤ base xs + c * (score (xs.map f) - target xs) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, score, cost, base, target, total]
    exact ⟨.nil, trivial, by grind⟩
  | cons s xs ih =>
    obtain ⟨hs, ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨hsel, hval, hcost⟩ := ih ht
    have localBound : f s ∈ s.menu ∧ (f s).cost ≤ s.base + c * ((f s).credit - s.target) := by
      rcases which s with l | r
      · rw [l]; exact ⟨hs.left, hs.low⟩
      · rw [r]; exact ⟨hs.right, hs.high⟩
    rw [List.map_cons]
    refine ⟨.cons localBound.1 hsel, congrArg ((f s).credit + ·) hval, ?_⟩
    have hsum := add_bounds c (f s).credit (score (xs.map f)) s.base (base xs)
      (f s).cost (cost (xs.map f)) s.target (target xs) 0 0
      (by have := localBound.2; grind) (by grind)
    change (f s).cost + cost (xs.map f) ≤
      (s.base + base xs) + c * (((f s).credit + score (xs.map f)) - (s.target + target xs))
    grind

/-- Switch from the last interval to the first. If the remaining suffix
can reach the target with the first interval unchanged, recurse there.
Otherwise the first interval is the unique one requiring adjustment. No
monotonicity of tree rewards and no divisibility of rewards are used. -/
theorem one_adjustment {c δ q : Rat} (xs : List (Slot V))
    (h : ∀ s ∈ xs, Local c δ s) (hlo : lo xs < q) (hhi : q ≤ hi xs) :
    ∃ es, Selection xs es ∧ q ≤ score es ∧
      cost es ≤ base xs + c * (q - target xs) + δ := by
  induction xs generalizing q with
  | nil =>
    change (0 : Rat) < q at hlo
    change q ≤ 0 at hhi
    grind
  | cons s xs ih =>
    obtain ⟨hs, ht⟩ := List.forall_mem_cons.mp h
    change s.before.credit + lo xs < q at hlo
    change q ≤ s.after.credit + hi xs at hhi
    by_cases split : q ≤ s.before.credit + hi xs
    · obtain ⟨es, hsel, hw, hc⟩ := ih (q := q - s.before.credit) ht (by grind) (by grind)
      refine ⟨s.before :: es, .cons hs.left hsel, ?_, ?_⟩
      · change q ≤ s.before.credit + score es; grind
      · have bound := add_bounds c s.before.credit (q - s.before.credit) s.base (base xs)
          s.before.cost (cost es) s.target (target xs) 0 δ (by have := hs.low; grind) hc
        have eq : s.before.credit + (q - s.before.credit) = q := by grind
        rw [eq, Rat.zero_add] at bound
        exact bound
    · have hlow : s.before.credit < q - hi xs := by grind
      have hhigh : q - hi xs ≤ s.after.credit := by grind
      obtain ⟨e, hm, hw, hc⟩ := hs.interpolate _ hlow hhigh
      obtain ⟨hsel, hval, hcost⟩ := ordinary xs ht Slot.after (fun _ => .inr rfl)
      change score (xs.map Slot.after) = hi xs at hval
      rw [hval] at hcost
      refine ⟨e :: xs.map Slot.after, .cons hm hsel, ?_, ?_⟩
      · change q ≤ e.credit + score (xs.map Slot.after); grind
      · have bound := add_bounds c (q - hi xs) (hi xs) s.base (base xs)
          e.cost (cost (xs.map Slot.after)) s.target (target xs) δ 0 hc (by grind)
        have eq : q - hi xs + hi xs = q := by grind
        rw [eq, Rat.add_zero] at bound
        exact bound

end Orienteering.DP
