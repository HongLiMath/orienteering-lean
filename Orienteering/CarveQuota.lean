import Orienteering.CarveSelect

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


variable [DecidableEq V] {m : Nat}

def bucket (c : List V) (us : List (Trip V)) := us.filter fun t => occurs c t.src

theorem bucket_mem : a ∈ bucket c us ↔ a ∈ us ∧ a.src ∈ c := by
  simp [bucket,occurs]

theorem Selected.quota (sel : Selected I g r D K m cs ts us es)
    (p : Packed I h r D (ts.map Trip.src) cs) (mc : c ∈ cs) :
    (bucket c us).length ≤ K := by
  by_cases le : c.length ≤ K
  · have bound := p.capacity mc (sel.sub.map Trip.src)
    rw [List.filter_map,List.length_map] at bound
    exact Nat.le_trans bound le
  have big : c ∈ large K cs := List.mem_filter.mpr ⟨mc,decide_eq_true (Nat.lt_of_not_le le)⟩
  have emp : bucket c us = [] := List.filter_eq_nil_iff.mpr
    fun t mt h => sel.avoids _ mt _ big (of_decide_eq_true h)
  rw [emp]; exact Nat.zero_le _

theorem select (I : Instance V) (hp : 0 ≤ h) (gp : 0 ≤ g)
    (dp : 0 < D) (size : pieces.flatten.length < L^4) (K : Nat)
    (paths : ∀ ts ∈ pieces, ∃ x y, Trail x y (ts.map edge))
    (short : ∀ t ∈ pieces.flatten, I.d t.src t.dst ≤ 2*g) :
    let ts := pieces.flatten
    let cs := pack I h D L ts.length (ts.map Trip.src)
    let r := (layers D L:Rat)*h
    ∃ us es, Selected I g r D K pieces.length cs ts us es := by
  have p := packed (xs := pieces.flatten.map Trip.src) (L := L) I hp dp
    (by rwa [List.length_map]) (n := pieces.flatten.length) (by rw [List.length_map]; exact Nat.le_refl _)
  obtain ⟨us,es,cap⟩ := clip_many (bs := large K _) (fun c m => p.diam c (List.mem_filter.mp m).1)
    paths short
  exact ⟨_,_,cap.select p gp (Rat.mul_nonneg Rat.natCast_nonneg hp) short⟩

theorem by_cell (sep : cs.Pairwise (Far I h)) (nn : 0 ≤ h) (us : List (Trip V)) :
    (cs.flatMap (fun c => bucket c us)).Perm (us.filter (kept cs)) := by
  induction cs with
  | nil =>
    have eq : us.filter (kept []) = [] := by simp [List.filter_eq_nil_iff,kept]
    rw [eq,List.flatMap_nil]
  | cons c cs ih =>
    obtain ⟨cross,rest⟩ := List.pairwise_cons.mp sep
    have disj : ∀ t : Trip V, t.src ∈ c → t.src ∉ cs.flatten := by
      intro t u m
      obtain ⟨b,mb,mt⟩ := List.mem_flatten.mp m
      have := cross b mb t.src u t.src mt
      rw [I.diag] at this
      exact Rat.not_le.mpr this nn
    let test := fun t : Trip V => occurs c t.src
    have a : (us.filter (kept (c::cs))).filter test = bucket c us := by
      rw [List.filter_filter]
      unfold bucket
      apply List.filter_congr
      intro t _
      simp only [test,occurs,kept,List.flatten_cons,List.mem_append]
      grind
    have b : (us.filter (kept (c::cs))).filter (fun t => !test t) = us.filter (kept cs) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro t _
      have := disj t
      simp only [test,occurs,kept,List.flatten_cons,List.mem_append]
      grind
    have perm := List.filter_append_perm test (us.filter (kept (c::cs)))
    rw [a,b] at perm
    rw [List.flatMap_cons]
    exact ((ih rest).append_left _).trans perm

end Orienteering.Discount.Carve
