import Orienteering.BinaryAssemble

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {xs ys : List V} {o : Proposal V} {L : DP.Labels V}
    {j₀ : Nat} {offs : List (Proposal V)}

variable {X : Type} {F : X → Eval Bool} {G : X → Bool} {us : List X}


theorem Paired.imp {U W : Type} {xs : List U} {ys : List W}
    {P Q : U → W → Prop} (h : Paired P xs ys) (f : ∀ x y, y ∈ ys → P x y → Q x y) :
    Paired Q xs ys := by
  induction h with
  | nil => exact .nil
  | cons d _ ih =>
    exact .cons (f _ _ (List.mem_cons_self) d) (ih fun x y m => f x y (.tail _ m))

omit [DecidableEq V] in
theorem NetworkCopy.change (a : NetworkCopy b Z net) (h : ArcBounds c net) :
    NetworkCopy c Z net := by
  refine ⟨a.sink,a.arcs.imp ?_⟩
  intro f e l r
  exact ⟨r.src,r.dst,r.emit,⟨r.credit.rep,(h e l).1⟩,⟨r.fee.rep,(h e l).2⟩⟩

omit [DecidableEq V] in
theorem NetworkCopy.mono (a : NetworkCopy b Z net) (l : b ≤ c) :
    NetworkCopy c Z net :=
  ⟨a.sink,a.arcs.imp fun _ _ _ r =>
    ⟨r.src,r.dst,r.emit,r.credit.mono l,r.fee.mono l⟩⟩

theorem Data.assembled (h : Data k T I B) {s t : V} (a : Card I book n H m)
    (f : FitsSize (book.network I s t) K) :
    NetworkCopy (emitBits I.vertices.length k K)
      (assemble T k n m s t book.ports book.all).out (book.network I s t) :=
  (h.assemble_spec s t a).1.change (h.raw.emitted_arcs (emitted_book I s t book) f.paths)

end Orienteering.Binary
