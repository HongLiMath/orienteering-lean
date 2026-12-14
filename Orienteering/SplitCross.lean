import Orienteering.SplitIdle

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}


def separated (cs : Cells V) (e : V × V) := ∀ D ∈ cs, D e.1 → ¬ D e.2

def boundaryEdges (cs : Cells V) (es : Pairs V) :=
  es.filter fun e => decide (separated cs e)

section
omit [DecidableEq V]

theorem separated_at (dis : Apart cs) (d : D ∈ cs) {u v : V} (du : D u) (nv : ¬ D v) :
    separated cs (u,v) := by
  intro C c cu cv
  by_cases eq : D = C
  · subst C; exact nv cv
  exact dis d c eq du cu

theorem separate_flip {u v : V} (h : separated cs (u,v)) : separated cs (v,u) :=
  fun D d dv du => h D d du dv

theorem boundary_degree (dis : Apart cs) (m : D ∈ cs) (es : Pairs V) :
    count D es = (deg (boundaryEdges cs es) D : Rat) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    change indicator D (u,v) + count D es = _
    rw [ih]
    have a : D u → ¬ D v → separated cs (u,v) := separated_at dis m
    have b : D v → ¬ D u → separated cs (u,v) := fun x y => separate_flip (separated_at dis m x y)
    have c : separated cs (u,v) → D u → ¬ D v := fun h => h D m
    simp only [deg,number,boundaryEdges,List.filter_cons,decide_eq_true_eq,touches,indicator]
    split <;> split <;> (try rw [List.filter_cons]) <;>
      (try simp only [decide_eq_true_eq]) <;> (try split) <;>
      (try simp only [List.length_cons,Rat.natCast_add]) <;> grind

theorem boundary_mass (dis : Apart cs) (sub : ac ⊆ cs) (es : Pairs V) :
    total (fun D => count D es) ac = (mass (boundaryEdges cs es) ac : Rat) := by
  induction ac with
  | nil => rfl
  | cons D ac ih =>
    rw [total,boundary_degree dis (sub (.head _)),ih (fun _ m => sub (.tail _ m)),mass,
      Rat.natCast_add]

end

theorem boundary_rate (split : Split H b F idle) (t : Rat)
    (kept : ∀ e ∈ es, F e.1 ∧ F e.2) :
    period b t (fun D => count D es) =
      (mass (boundaryEdges (groups b F true ++ idle) es) (groups b F true) : Rat) * t := by
  rw [period_groups _ _ F _ (fun r => missing_count F (b.cell r) es kept)]
  rw [boundary_mass split.apart (fun _ e => List.mem_append.mpr (.inl e))]

end

end Orienteering.Growth.Param
