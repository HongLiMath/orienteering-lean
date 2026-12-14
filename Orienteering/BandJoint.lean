import Orienteering.BandMenu

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)}

def Together (s : Scales slots (variationFactor q) E) (I : Instance V) (a : V)
    (R t H : Rat) (k : Nat) (ys : List V) (qs : List (V × V)) (bs : List (Row V)) :=
  bs ∈ menu s I a R H k ∧ bs.length ≤ qs.length ∧
  (bs.map Row.pairs).flatten = qs ∧
  (bs.map Row.pairs).Pairwise (Apart I a (Band.spacing R H k)) ∧
  ∀ b ∈ bs, Represents s I a R t H k ys b

omit [DecidableEq V] in
theorem lift_rows {U Y : Type} {P : Y → Prop} (f : Y → U) (us : List U)
    (w : ∀ u ∈ us, ∃ y, f y = u ∧ P y) :
    ∃ ys : List Y, ys.map f = us ∧ ∀ y ∈ ys, P y := by
  induction us with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨y,rfl,hy⟩ := w u (.head _)
    obtain ⟨zs,rfl,h⟩ := ih fun _ m => w _ (.tail _ m)
    exact ⟨y::zs,rfl,List.forall_mem_cons.mpr ⟨hy,h⟩⟩

omit [DecidableEq V] in
theorem enumerated {U : Type} (alphabet us : List U) (k : Nat)
    (h : ∀ x ∈ us, x ∈ alphabet) (len : us.length ≤ k) : us ∈ words alphabet k := by
  induction k generalizing us with
  | zero =>
    have emp : us = [] := by simpa using len
    simp [emp,words]
  | succ k ih =>
    cases us with
    | nil => simp [words]
    | cons x us =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,h x (.head _),List.mem_map.mpr ⟨us,ih us (fun _ m => h _ (.tail _ m))
          (by simpa using len),rfl⟩⟩)

theorem joint (ep : 256 ≤ E) (pos : 0 < R) (room : 6*R < H)
    (cap : 2*k+1 ≤ slots) (wide : need R H k ≤ (settingFor q s.fineDepth R).width)
    (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix ys vs) (sm : Strip.Small I a R ys)
    (sel : Selection I a R ys qs) (size : qs.length ≤ k) :
    Saving s I a R k t ys ∨ ∃ bs, Together s I a R t H k ys qs bs := by
  by_cases h : Saving s I a R k t ys
  · exact .inl h
  have nn : 0 ≤ Band.spacing R H k := by
    have : 0 ≤ reach R H k := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
    unfold Band.spacing margin
    grind
  obtain ⟨gs,all,len,sp,each⟩ := partition (Rat.le_of_lt pos) nn sel size
  have use : ∀ g ∈ gs, ∃ b : Row V, b.pairs = g ∧ Represents s I a R t H k ys b := by
    intro g m
    obtain ⟨near,p,small⟩ := each g m
    exact (compact_row ep pos room cap wide nd lim light sub sm p small near).resolve_left h
  obtain ⟨bs,rfl,built⟩ := lift_rows Row.pairs gs use
  rw [List.length_map] at len
  refine .inr ⟨bs,?_,len,all,sp,built⟩
  refine enumerated _ _ _ ?_ (Nat.le_trans len size)
  intro b m
  exact (built b m).member (each _ (List.mem_map.mpr ⟨b,m,rfl⟩)).2.2

theorem Together.protected_pairs (h : Together s I a R t H k ys qs bs)
    (e : V × V) (m : e ∈ qs) :
    ∃ b ∈ bs, e ∈ b.pairs ∧ Represents s I a R t H k ys b := by
  rw [← h.2.2.1] at m
  obtain ⟨g,m',me⟩ := List.mem_flatten.mp m
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m'
  exact ⟨b,mb,me,h.2.2.2.2 b mb⟩

end Orienteering.Discount.Carve.Band
