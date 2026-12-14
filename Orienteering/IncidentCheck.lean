import Orienteering.IncidentGrid

/-! An executable sufficient test. Given a transportation cost K, a
real route of length at most K is always affordable because K ≤ L.
Longer routes must pay their own length and K out of the rounded
incident bound. Different rows can use different actual routes. -/
namespace Orienteering.Incident
open Strip Grid Transport
variable {V : Type} (I : Instance V) [DecidableEq V]

def routes (x y : V) (R : Rat) (A : List V) := (rows I x y R A).map (tidy x y)

def pays (x y : V) (R K : Rat) (q p : List V) :=
  decide (value I q ≤ reward I x y p ∧
    (length I x y p ≤ K ∨ length I x y p + K ≤ charge I x y R q))

def meets (x y : V) (R K : Rat) (ps : List (List V)) (q : List V) :=
  ps.any (pays I x y R K q)

def check (a x y : V) (R : Rat) (A : List V) :=
  let qs := rows I x y R A
  let ps := qs.map (tidy x y)
  qs.all fun q =>
    meets I x y R (volume I (straight x y).flow) ps q &&
    (orderedPairs I).all fun z =>
      if I.d z.1 z.2 = R ∧ 2*(I.d a z.2 - I.d a z.1) < R then
        meets I x y R (volume I (turn x z.1 z.2 y).flow) ps q
      else true

/-- The check uses only the instance, endpoints, scale and allowed set.
The analysis chooses one of the tested transports from the comparison. -/
theorem tested {a x y : V} {R : Rat} {A vs q : List V}
    (ok : check I a x y R A = true) (mem : q ∈ rows I x y R A)
    (pos : 0 ≤ R) (e : Ends x y vs) :
    ∃ w save, Plan I a R x y vs w save ∧ volume I w.flow ≤ along I.d vs ∧
      meets I x y R (volume I w.flow) (routes I x y R A) q = true := by
  obtain ⟨directTest,all⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok q mem)
  by_cases h : Hit I a R vs
  · obtain ⟨⟨u,v⟩,m,dev,eq⟩ := h
    change I.d u v = R at eq
    have b : 2*(I.d a v - I.d a u) < R := by rw [← eq]; exact dev
    have test := List.all_eq_true.mp all (u,v) (pair_mem I u v)
    dsimp only at test
    rw [if_pos ⟨eq,b⟩] at test
    have half : 2*(R/2) = R := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
    refine ⟨turn x u v y,R/2,⟨turn_ok I a R x y u v eq dev,⟨rfl,rfl⟩,?_,by grind,
      fun _ => by grind⟩,?_,test⟩
    · simp only [turn,Transport.span,DP.total]; grind
    · have := via_pair I e m
      simp only [turn,volume,DP.total,Rat.one_mul]
      rw [I.symm v u]
      grind
  · refine ⟨straight x y,0,⟨straight_ok I a R x y,⟨rfl,rfl⟩,?_,Rat.le_refl,
      fun m => (h m).elim⟩,?_,directTest⟩
    · simp only [straight,Transport.span,DP.total]; grind
    · simp only [straight,volume,DP.total,Rat.one_mul,Rat.add_zero]
      exact direct I e

theorem sound {a x y : V} {R : Rat} {A vs : List V}
    (ok : check I a x y R A = true) (pos : 0 ≤ R) (nd : A.Nodup)
    (e : Ends x y vs) (simple : vs.Nodup) (avail : vs ⊆ A) :
    ∃ p ∈ routes I x y R A, p ⊆ A ∧ value I vs ≤ reward I x y p ∧
      ∃ w save, Plan I a R x y vs w save ∧
        length I x y p + volume I w.flow ≤ 2 * along I.d vs + unit I R := by
  obtain ⟨q,m,dom,cost⟩ := upper I pos nd e simple avail
  obtain ⟨w,save,plan,lb,test⟩ := tested I ok m pos e
  obtain ⟨p,pm,sat⟩ := List.any_eq_true.mp test
  obtain ⟨gain,le⟩ := of_decide_eq_true sat
  refine ⟨p,pm,?_,Rat.le_trans dom gain,w,save,plan,?_⟩
  · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm
    exact List.Subset.trans (tidy_sublist x y r).subset (Knapsack.sub I _ _ rm).subset
  · have := unit_pos I pos
    grind

end Orienteering.Incident
