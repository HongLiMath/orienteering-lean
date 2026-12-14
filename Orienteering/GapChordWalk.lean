import Orienteering.GapChord

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}

variable {allowed : V × V → Bool} {β W : Rat} {L R : Slot V → Rat} {G : Prune.Graph V}


variable {Z : Region V} {δ : Rat}

/-- The first copy keeps every vertex. A path in the second copy is
removed after inserting a single edge between two real components. -/
def joined (I : Instance V) (x y : V) (H es : Pairs V) :=
  let qs := chord I x y H es :: es
  H ++ qs ++ carve I x y qs qs.length

def viaChord (I : Instance V) (x y : V) (H es : Pairs V) :=
  Euler.walk x y (joined I x y H es)

theorem joined_size (I : Instance V) (x y : V) (H es : Pairs V) :
    (viaChord I x y H es).length ≤ 2*(H.length+2*(es.length+1)) := by
  let qs := chord I x y H es :: es
  have le := (carve_size I x y qs qs.length).length_le
  have len : qs.length = es.length+1 := rfl
  have h := (Euler.walk_size x y (H ++ qs ++ carve I x y qs qs.length)).1
  rw [List.length_append,List.length_append] at h
  change (Euler.walk x y (H ++ qs ++ carve I x y qs qs.length)).length ≤ _
  omega

theorem closed_toggle (net : ∀ v, total (divergence v) H = 0)
    (p : Toggle x y qs ds) : Parity x y (H ++ qs ++ ds) := by
  intro v
  obtain ⟨a,w,e⟩ := p v
  have whole : Whole (total (divergence v) qs) := Whole.total (fun e _ => integral_incidence _ _)
  refine ⟨a+_,w.add whole,?_⟩
  rw [total_append,total_append,net,e]
  grind

theorem viaChord_spec (s : Spans G xs (H ++ es)) (start : x ∈ xs) (finish : y ∈ xs)
    (net : ∀ v, total (divergence v) H = 0) (nn : 0 ≤ δ)
    (small : ∀ u v, onPath H u → onPath H v → I.d u v ≤ δ) :
    xs ⊆ route x y (viaChord I x y H es) ∧
      length I x y (viaChord I x y H es) + I.d x y ≤
        2*total (metric I) es + total (metric I) H + 2*δ := by
  let e := chord I x y H es
  let qs := e::es
  let ds := carve I x y qs qs.length
  obtain ⟨conn,price⟩ := chord_spec (s.link I start finish) nn small
  have bound : metric I e ≤ δ := price
  obtain ⟨toggle,save⟩ := carve_spec (Nat.le_refl qs.length) conn
  have support : H ++ es ⊆ H ++ qs ++ ds := by
    intro a m
    apply List.mem_append.mpr
    exact .inl (List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun w => .tail _ w)))
  obtain ⟨cover,len⟩ := Euler.walk_spec I (closed_toggle net toggle) s.whole start
    (fun a h b g eq => (s.edges a h b g eq).imp (fun w => support w) (fun w => support w))
  have cut : total (metric I) ds + I.d x y ≤ total (metric I) qs := save
  have same : total (metric I) qs = metric I e + total (metric I) es := rfl
  rw [total_append,total_append] at len
  refine ⟨cover,?_⟩
  change length I x y (Euler.walk x y (H ++ qs ++ ds)) + I.d x y ≤ _
  grind

end Gap
end Orienteering.Discount
