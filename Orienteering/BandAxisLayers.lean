import Orienteering.BandAxisInsertLink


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



variable {s₀ : Growth.Record V} {f₂ : Wood V} {g₁ : List (Frame V)}


def schedules (f : Wood V) (j : Nat) (r : Growth.Record V) :=
  let c := r.periods.map Frame.before ++ [r.last]
  let z := collect (fun s : State V =>
    selectAll (fun e : V × V => ⟨decide (s.rep e.1 = s.rep e.2),j⟩) f.links) c
  charged (8*(r.periods.length+1)) z

theorem schedule_eq (f : Wood V) (j : Nat) (r : Growth.Record V) :
    (schedules f j r).out = Wood.through f r.periods r.last := by
  simp only [schedules,charged,collect_out,select_out,Wood.through]
  rfl

def scheduleRate (n j : Nat) := 8*(n+1)+repeated (n+1) (spanWork n j+n)+4

theorem schedule_le (a : f₀.links.length ≤ n) (d : r₀.periods.length ≤ n) (j : Nat) :
    Fits (schedules f₀ j r₀) (scheduleRate n j) := by
  have b : (r₀.periods.map Frame.before ++ [r₀.last]).length ≤ n+1 := by
    rw [List.length_append,List.length_map]
    exact Nat.succ_le_succ d
  unfold schedules scheduleRate
  refine charge_le (Nat.mul_le_mul_left 8 (Nat.succ_le_succ d)) (fits_collect b (fun s _ => ?_))
  refine ⟨Nat.le_trans (select_work a (fun _ => Nat.le_refl j)) (Nat.le_add_right ..),?_⟩
  rw [select_out]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans a (Nat.le_add_left ..))

theorem schedule_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => scheduleRate (f N) (g N) :=
  let a := p.plus (constant 1)
  (((constant 8).times a).plus (repeated_poly a ((span_poly p q).plus p))).plus (constant 4)

def labelPrefix (I : Instance V) (es : Pairs V) (k : Nat) :=
  let f := Wood.Measure.build I ⟨[],[]⟩ (es.take k)
  let z := I.vertices.map (fun v w => decide (f.out.wood.name w = f.out.wood.name v))
  (⟨z,f.work+8*(es.length+I.vertices.length+1)⟩ : Result _)

theorem label_prefix_eq (I : Instance V) (es : Pairs V) (k : Nat) :
    (labelPrefix I es k).out =
      let f := Wood.phase I (es.take k)
      I.vertices.map (fun v w => decide (f.name w = f.name v)) := by
  simp only [labelPrefix,Wood.Measure.build_eq]
  rfl

def labelRate (n : Nat) := linkRate n+8*(n+n+1)+n

theorem label_prefix_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n) (k : Nat) :
    Fits (labelPrefix I es k) (labelRate n) := by
  have a := (Wood.Measure.build_le I ⟨[],[]⟩ (es.take k) hi (Nat.zero_le _)).2
  have d : (es.take k).length ≤ n := Nat.le_trans (List.take_sublist ..).length_le len
  have h := Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ d) _)
  refine ⟨Nat.le_trans (Nat.add_le_add (Nat.le_trans h ?_)
    (Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.add_le_add len hi)))) (Nat.le_add_right ..),?_⟩
  · unfold linkRate; omega
  · simp only [labelPrefix,List.length_map]; exact Nat.le_trans hi (Nat.le_add_left ..)

theorem label_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => labelRate (f N) :=
  ((link_poly p).plus ((constant 8).times ((p.plus p).plus (constant 1)))).plus p

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
