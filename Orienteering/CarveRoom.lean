import Orienteering.CarveAssign

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


structure Short (I : Instance V) (g : Rat) (n : Nat) (a : Trip V) : Prop where
  span : I.d a.src a.dst ≤ 2*g
  trace : Trail a.src a.dst a.arcs
  len : a.arcs.length ≤ n
  close : ∀ e ∈ a.arcs, I.d a.src e.1 ≤ 2*g ∧ I.d a.src e.2 ≤ 2*g

def Tagged (Z : List V) (ts : List (Trip V)) :=
  ∀ a ∈ ts, a.src ∈ Z ∧ a.dst ∈ Z

omit [DecidableEq V] in
theorem routes (sh : ∀ a ∈ us, Short I g n a) :
    Routes n (us.map edge) (us.flatMap Trip.arcs) := by
  induction us with
  | nil => exact .nil
  | cons t ts ih =>
    have q := sh t (.head _)
    exact .cons q.trace q.len (ih (fun _ m => sh _ (.tail _ m)))

theorem room (sh : ∀ a ∈ us, Short I g n a) (nn : 0 ≤ g)
    {e : V × V} (m : e ∈ (bucket c us).flatMap Trip.arcs) (Z : List V) :
    (area I g Z c).inside e ∧ ∀ x, x = e.1 ∨ x = e.2 →
      ∀ y, I.d x y < 2*g → (area I g Z c).allowed y := by
  obtain ⟨a,ma,me⟩ := List.mem_flatMap.mp m
  obtain ⟨mu,mc⟩ := bucket_mem.mp ma
  obtain ⟨u,v⟩ := (sh _ mu).close e me
  constructor
  · exact (Bool.and_eq_true _ _).mpr
      ⟨area_mem.mpr ⟨_,mc,by grind⟩,area_mem.mpr ⟨_,mc,by grind⟩⟩
  intro x hx y d
  have := I.triangle a.src x y
  exact area_mem.mpr ⟨_,mc,by grind⟩

theorem applies (nn : 0 ≤ g) (sh : ∀ a ∈ us, Short I g n a) (Z : List V) (cs : List (List V)) :
    Batch.applies (jobs I g Z (us.map edge) cs) (pathsFor us) n := by
  intro j mj
  obtain ⟨⟨c,_,rfl⟩,_⟩ := job_mem.mp mj
  rw [task_qs,paths_task]
  exact ⟨routes (fun _ m => sh _ (bucket_mem.mp m).1),
    fun _ m => (room sh nn m Z).1⟩

theorem margin (nn : 0 ≤ g) (sh : ∀ a ∈ us, Short I g n a) (tag : Tagged Z us)
    (cs : List (List V)) :
    Batch.Margin I (jobs I g Z (us.map edge) cs) (pathsFor us) Z (2*g) := by
  constructor
  · intro j mj e m
    obtain ⟨⟨c,_,rfl⟩,_⟩ := job_mem.mp mj
    rw [task_qs] at m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact tag t (bucket_mem.mp mt).1
  · intro j mj v mv
    obtain ⟨⟨c,_,rfl⟩,_⟩ := job_mem.mp mj
    exact decide_eq_true mv
  · intro j mj u v near
    obtain ⟨⟨c,_,rfl⟩,_⟩ := job_mem.mp mj
    exact decide_eq_true near
  intro j mj e me
  obtain ⟨⟨c,_,rfl⟩,_⟩ := job_mem.mp mj
  rw [paths_task] at me
  exact (room sh nn me Z).2

theorem skip (I : Instance V) (g : Rat) (Z : List V) (qs : List (V × V)) (cs : List (List V)) :
    ∀ j ∈ jobs I g Z qs cs, ∀ v ∈ Z, ¬j.zone.vet v := by
  intro j mj v m
  obtain ⟨⟨c,_,rfl⟩,_⟩ := job_mem.mp mj
  simp [task,area,m]

theorem Selected.local_jobs (s : Selected I g r D K m cs ts us es)
    (p : Packed I (10*g) r D (ts.map Trip.src) cs) (nn : 0 ≤ g)
    (sh : ∀ a ∈ us, Short I g n a) (tag : Tagged Z us)
    (fix : ∀ x ∈ Z, A x) (lim : 4*r+16*g ≤ κ) (pos : 0 ≤ κ) (cap : (K:Rat)*κ ≤ α) :
    ∀ j ∈ jobs I g Z (us.map edge) cs, Local I A Z κ α j := by
  intro j mj
  obtain ⟨⟨c,mc,rfl⟩,ne⟩ := job_mem.mp mj
  refine ⟨ne,?_,fun _ _ h l => diameter (p.diam c mc) lim h l,?_⟩
  · intro e me
    rw [task_qs] at me
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp me
    obtain ⟨mu,m⟩ := bucket_mem.mp mt
    obtain ⟨l,r⟩ := tag _ mu
    have span := (sh _ mu).span
    refine ⟨fix _ l,fix _ r,l,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
    · exact area_mem.mpr ⟨_,m,by change I.d t.src t.src ≤ _; rw [I.diag]; grind⟩
    exact area_mem.mpr ⟨_,m,by change I.d t.src t.dst ≤ _; grind⟩
  rw [task_qs,List.length_map]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (s.quota p mc)) pos) cap

end Orienteering.Discount.Carve
