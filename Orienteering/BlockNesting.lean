import Orienteering.CutFlow

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E] [DecidableEq V]


def Within (b c : Block V) := ∀ x, b.mask x → c.mask x
def Separate (b c : Block V) := ∀ x, b.mask x → ¬c.mask x
def Nested (bs : List (Block V)) := ∀ b ∈ bs, ∀ c ∈ bs,
  Within b c ∨ Within c b ∨ Separate b c

theorem Within.trans (p : Within b c) (q : Within c r) : Within b r := fun x h => q x (p x h)
theorem Separate.flip (p : Separate b c) : Separate c b := fun x h m => p x m h

def keep (I : Instance V) (r b : Block V) :=
  !(I.vertices.all (fun x => !b.mask x || r.mask x))

theorem keep_iff : keep I r b ↔ ¬Within b r := by
  have eq : I.vertices.all (fun x => !b.mask x || r.mask x) = true ↔ Within b r := by
    rw [List.all_eq_true]
    constructor
    · intro h x m
      simpa [m] using h x (I.complete x)
    intro h x _
    cases m : b.mask x
    · simp
    simp [h x m]
  simp [keep,← eq]

def outer (I : Instance V) (top : List (Block V)) (r : Block V) := r :: top.filter (keep I r)

def Flat (top : List (Block V)) :=
  ∀ b ∈ top, ∀ c ∈ top, ∀ x, b.mask x → c.mask x → b = c

/-- The remaining list is obtained from the original list by dropping
terms contained in the current disjoint outer blocks. The last field
also accounts for repeated occurrences and equal masks. -/
structure Nesting (all bs top : List (Block V)) : Prop where
  live : bs ⊆ all
  old : top ⊆ all
  flat : Flat top
  once : top.Nodup
  compatible : ∀ b ∈ top, ∀ c ∈ bs, Within b c ∨ Separate b c
  saved : ∀ z : Block V → Rat,
    (∀ b ∈ all, ∀ c ∈ top, Within b c → z b = 0) → total z all = total z bs

theorem Nesting.start (all : List (Block V)) : Nesting all all [] :=
  ⟨fun _ m => m, by simp, by simp [Flat], by simp, by simp, fun _ _ => rfl⟩

theorem Nesting.contains (r : Block V) (I : Instance V)
    (mb : b ∈ top) : ∃ c ∈ outer I top r, Within b c := by
  by_cases inc : Within b r
  · exact ⟨r,List.mem_cons_self,inc⟩
  exact ⟨b,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mb,keep_iff.mpr inc⟩),fun _ k => k⟩

theorem Nesting.beside (h : Nesting all bs top) (m : r ∈ bs) (mb : b ∈ top.filter (keep I r)) :
    Separate b r :=
  (h.compatible _ (List.mem_filter.mp mb).1 _ m).resolve_left
    (keep_iff.mp (List.mem_filter.mp mb).2)

theorem Nesting.outer_flat (h : Nesting all bs top) (m : r ∈ bs) (I : Instance V) :
    Flat (outer I top r) := by
  intro b mb c mc x u v
  rcases List.mem_cons.mp mb with rfl | mb <;> rcases List.mem_cons.mp mc with eq | mc
  · exact eq.symm
  · exact False.elim (h.beside m mc x v u)
  · subst c; exact False.elim (h.beside m mb x u v)
  exact h.flat _ (List.mem_filter.mp mb).1 _ (List.mem_filter.mp mc).1 x u v

end Orienteering.Discount
