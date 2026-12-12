import InfiniteCM.ReesDefs

namespace InfiniteCM
open Cardinal Set
universe u

abbrev Cell (I L G : Type u) := I × G × L
abbrev Edge (I L G : Type u) := Cell I L G × Cell I L G × Cell I L G

variable {I L G : Type u} [Group G]

def Apart (e d : Edge I L G) : Prop :=
  e.1 ≠ d.1 ∧ e.2.1 ≠ d.2.1 ∧ e.2.2 ≠ d.2.2

def Matching (P : L → I → Option G) (M : Set (Edge I L G)) : Prop :=
  (∀ e ∈ M, Hit P e.1 e.2.1 e.2.2) ∧ ∀ e ∈ M, ∀ d ∈ M, e = d ∨ Apart e d

def Room (P : L → I → Option G) : Prop :=
  ∀ J : Set I, #J < #I → ∀ c : Cardinal.{u}, c < #I →
    c ≤ #{w : L × G // ∃ j, j ∉ J ∧ P w.1 j ≠ none}

noncomputable def flipP (P : L → I → Option G) (i : I) (l : L) : Option G :=
  (P l i).map (·⁻¹)

def Sparse (M : Set (Edge I L G)) (r : Edge I L G → Prop) : Prop :=
  ∀ e ∈ M, ∀ d ∈ M, r e → r d → e = d

def Added (P : L → I → Option G) (M N : Set (Edge I L G))
    (D : Set (Cell I L G)) (f : Edge I L G → Cell I L G) : Prop :=
  Matching P N ∧ M ⊆ N ∧ (∀ e ∈ N, e ∈ M ∨ f e ∈ D) ∧ D ⊆ f '' N

end InfiniteCM
