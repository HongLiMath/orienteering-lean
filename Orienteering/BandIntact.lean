import Orienteering.BandCommon

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {zs : List V}

/-- The algorithm guesses the list of vertices zs. Only the analysis
assigns the clean boundary witnessing each entry. -/
def Contacts (I : Instance V) (a : V) (R t : Rat) (zs vs : List V) :=
  ∀ z ∈ zs, (∃ c, Contact I a z R t c vs) ∧ ∀ w ∈ vs, I.d z w ≤ envelope I t

theorem Contacts.retained (h : Contacts I a R t zs vs) (m : u ∈ vs) :
    mask I (I.d a) zs t u := by
  apply List.all_eq_true.mpr
  intro z mz
  obtain ⟨⟨_,cz⟩,cap⟩ := h z mz
  exact Bool.and_eq_true _ _ |>.mpr ⟨cz.keep_all m,decide_eq_true (cap _ m)⟩

theorem Contacts.projects (h : Contacts I a R t zs vs) (m : u ∈ vs) :
    project I (I.d a) x zs t u = I.d a u := congrArg _ (fixed (h.retained m))

theorem Contacts.no_loss (h : Contacts I a R t zs vs) (K : Instance V) (nn : 0 ≤ t)
    (eq : ∀ u ∈ vs, p u = I.d a u) :
    Strip.along (impose K p t nn zs).d vs = Strip.along K.d vs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨c,cz⟩ := (h z (.head _)).1
    obtain ⟨ls,rs,rfl⟩ := List.append_of_mem cz.member
    let J := impose K p t nn zs
    refine Eq.trans ?_ (ih (fun w m => h w (.tail _ m)))
    rw [impose,split_at _ ls z rs,split_at J.d ls z rs]
    have sub : ls++[z] ⊆ ls++z::rs := by
      intro u m
      rcases List.mem_append.mp m with m|m
      · exact List.mem_append.mpr (.inl m)
      rw [List.mem_singleton.mp m]
      exact List.mem_append.mpr (.inr (.head _))
    obtain ⟨low,high⟩ := cz.sides
    have ze := eq z cz.member
    congr 1
    · apply agrees_along
      intro u m v n
      apply same _ nn
      have := low u m
      have := low v n
      simp only [allowed,decide_eq_true_eq,eq u (sub m),eq v (sub n),ze]
      grind
    apply agrees_along
    intro u m v n
    apply same _ nn
    have := high u m
    have := high v n
    simp only [allowed,decide_eq_true_eq,eq u (List.mem_append.mpr (.inr m)),
      eq v (List.mem_append.mpr (.inr n)),ze]
    grind

theorem Contacts.intact [DecidableEq V] (h : Contacts I a R t zs (route x y xs))
    (nn : 0 ≤ t) :
    let J := common I (I.d a) x zs t nn
    length J x y xs = length I x y xs ∧ reward J x y xs = reward I x y xs := by
  intro J
  constructor
  · rw [← Strip.route_length,← Strip.route_length]
    refine Eq.trans (h.no_loss _ nn (p:=project I (I.d a) x zs t)
      (fun _ m => h.projects m)) ?_
    apply agrees_along
    intro u m v n
    change I.d (retract x (mask I (I.d a) zs t) u) (retract x (mask I (I.d a) zs t) v) = _
    rw [fixed (h.retained m),fixed (h.retained n)]
  have ⟨verts,weights⟩ := common_profiles I (I.d a) x nn zs
  unfold reward value
  rw [show J.vertices = I.vertices from verts]
  generalize I.vertices = us
  induction us with
  | nil => rfl
  | cons v us ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    by_cases m : v ∈ route x y xs
    · have hv : J.w v = I.w v := Eq.trans (congrFun weights v) (if_pos (h.retained m))
      rw [if_pos m,if_pos m,hv]
    rw [if_neg m,if_neg m]

theorem return_common [DecidableEq V] (nn : 0 ≤ t) (m : mask I p zs t y) (x : V) (w : List V) :
    let J := common I p x zs t nn
    let ws := w.map (retract x (mask I p zs t))
    length I x y ws ≤ length J x y w ∧ reward J x y w ≤ reward I x y ws := by
  intro J ws
  have ⟨verts,weights⟩ := common_profiles I p x nn zs
  have paid (v : V) (pos : 0 < J.w v) :
      retract x (mask I p zs t) v = v ∧ J.w v = I.w v := by
    have hv : J.w v = if mask I p zs t v then I.w v else 0 := congrFun weights v
    by_cases kept' : mask I p zs t v
    · exact ⟨fixed kept',hv.trans (if_pos kept')⟩
    rw [hv,if_neg kept'] at pos
    exact False.elim (Rat.lt_irrefl pos)
  have d := back_length (I:=I) (J:=J) _ (common_below I p x nn zs) x y w
  have r := back_reward (I:=I) (J:=J) _ verts paid x y w
  rw [retract_first,fixed m] at d r
  exact ⟨d,r⟩

end Orienteering.Discount.Carve.Band.Boundary
