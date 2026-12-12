import InfiniteCM.Bateman
import InfiniteCM.Grid
import Mathlib.Logic.Equiv.Option

/-!
# From Rees semigroups to matchings

A complete mapping on a zero-adjoined carrier must fix zero. This identifies
both Rees problems with the three-coordinate matching relation `Hit`.
Reversing the two operands and inverting group labels exchanges the index
sets. When the group is infinite and dominates both index sets, variations
of its label already supply all the triples needed for transfinite matching.
-/

namespace InfiniteCM

open Cardinal Function
universe u

variable {I L G : Type u} [Group G]

/-- Ordinary Rees multiplication with sandwich matrix `P`. -/
noncomputable def rees (P : L → I → G) (x y : Cell I L G) : Cell I L G :=
  (x.1, x.2.1 * P x.2.2 y.1 * y.2.1, y.2.2)

/-- Rees multiplication with zero. Both the zero element and the forbidden
entries of the sandwich matrix are represented by `none`. -/
noncomputable def reesZero (P : L → I → Option G) :
    Option (Cell I L G) → Option (Cell I L G) → Option (Cell I L G) :=
  fun a b => a.elim none fun x => b.elim none fun y =>
    (P x.2.2 y.1).map (fun p => (x.1, x.2.1 * p * y.2.1, y.2.2))

theorem rees_assoc (P : L → I → G) (x y z : Cell I L G) :
    rees P (rees P x y) z = rees P x (rees P y z) := by
  simp [rees, mul_assoc]

theorem reesZero_assoc (P : L → I → Option G) (x y z : Option (Cell I L G)) :
    reesZero P (reesZero P x y) z = reesZero P x (reesZero P y z) := by
  rcases x with _ | x
  · rfl
  rcases y with _ | y
  · cases z <;> rfl
  rcases z with _ | z
  · cases reesZero P (some x) (some y) <;> rfl
  cases h : P x.2.2 y.1 <;> cases k : P y.2.2 z.1 <;>
    simp [reesZero, h, k, mul_assoc]

private theorem zero_hit (P : L → I → Option G) (x y z : Cell I L G) :
    reesZero P (some x) (some y) = some z ↔ Hit P x y z := by
  cases h : P x.2.2 y.1 <;> simp [reesZero, Hit, h, eq_comm]

private theorem restrict_to_some {A : Type u} (e : Option A ≃ Option A)
    (h : e none = none) (a : A) : some (e.removeNone a) = e (some a) := by
  apply e.removeNone_some
  cases he : e (some a) with
  | none => exact False.elim (Option.some_ne_none _ (e.injective (he.trans h.symm)))
  | some b => exact ⟨b, rfl⟩

theorem zero_iff (P : L → I → Option G) : HasCM (reesZero P) ↔ Solvable P := by
  constructor
  · rintro ⟨f, hf, hg⟩
    let F := Equiv.ofBijective f hf
    let H := Equiv.ofBijective (fun x => reesZero P x (f x)) hg
    have hH : H none = none := rfl
    have hF : F none = none := by
      obtain ⟨x, hx⟩ := hf.surjective none
      have hx0 : H x = none := by
        change reesZero P x (f x) = none
        rw [hx]
        cases x <;> rfl
      have : x = none := H.injective (hx0.trans hH.symm)
      subst x
      exact hx
    refine ⟨F.removeNone, H.removeNone, F.removeNone.bijective, H.removeNone.bijective,
      fun x => ?_⟩
    rw [← zero_hit, restrict_to_some F hF, restrict_to_some H hH]
    rfl
  · rintro ⟨f, g, hf, hg, h⟩
    let F := Equiv.optionCongr (Equiv.ofBijective f hf)
    let H := Equiv.optionCongr (Equiv.ofBijective g hg)
    refine ⟨F, F.bijective, ?_⟩
    have eq : (fun x => reesZero P x (F x)) = H := by
      funext x
      cases x with
      | none => rfl
      | some x => exact (zero_hit P _ _ _).mpr (h x)
    rw [eq]
    exact H.bijective

theorem ordinary_iff (P : L → I → G) :
    HasCM (rees P) ↔ Solvable (fun l i => some (P l i)) := by
  constructor
  · rintro ⟨f, hf, hg⟩
    exact ⟨f, fun x => rees P x (f x), hf, hg, fun x => ⟨_, rfl, rfl⟩⟩
  · rintro ⟨f, g, hf, hg, h⟩
    have eq : g = (fun x => rees P x (f x)) := by
      funext x
      obtain ⟨p, hp, he⟩ := h x
      rw [← Option.some.inj hp] at he
      exact he
    exact ⟨f, hf, eq ▸ hg⟩

/-- The anti-isomorphism on nonzero cells. -/
noncomputable def swapCell : Cell I L G ≃ Cell L I G where
  toFun x := (x.2.2, x.2.1⁻¹, x.1)
  invFun x := (x.2.2, x.2.1⁻¹, x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem flip_hit {P : L → I → Option G} {x y z : Cell I L G}
    (h : Hit P x y z) : Hit (flipP P) (swapCell y) (swapCell x) (swapCell z) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p⁻¹, ?_, ?_⟩
  · simp [swapCell, flipP, hp]
  · simp [swapCell, mul_assoc]

private theorem flip_solvable {P : L → I → Option G} (h : Solvable P) :
    Solvable (flipP P) := by
  obtain ⟨f, g, hf, hg, hit⟩ := h
  let E : Cell I L G ≃ Cell L I G := swapCell
  let F := Equiv.ofBijective f hf
  let A := E.symm.trans F.symm
  refine ⟨E ∘ A, E ∘ g ∘ A, E.bijective.comp A.bijective,
    E.bijective.comp (hg.comp A.bijective), fun x => ?_⟩
  have eq : E (f (A x)) = x := by
    change E (F (F.symm (E.symm x))) = x
    simp
  have h' : Hit (flipP P) (E (f (A x))) (E (A x)) (E (g (A x))) :=
    flip_hit (hit (A x))
  rw [eq] at h'
  exact h'

theorem flip_iff (P : L → I → Option G) : Solvable (flipP P) ↔ Solvable P := by
  refine ⟨fun h => ?_, flip_solvable⟩
  have eq : flipP (flipP P) = P := by
    funext l i
    cases hp : P l i <;> simp [flipP, hp]
  exact eq ▸ flip_solvable h

variable [Nonempty I] [Nonempty L]

theorem regular_of_solvable {P : L → I → Option G} (h : Solvable P) :
    (∀ l, ∃ i, P l i ≠ none) ∧ (∀ i, ∃ l, P l i ≠ none) := by
  obtain ⟨f, g, hf, _, hit⟩ := h
  constructor
  · intro l
    let x : Cell I L G := (Classical.arbitrary I, 1, l)
    obtain ⟨p, hp, _⟩ := hit x
    exact ⟨(f x).1, hp ▸ Option.some_ne_none _⟩
  · intro i
    obtain ⟨x, hx⟩ := hf.surjective (i, 1, Classical.arbitrary L)
    obtain ⟨p, hp, _⟩ := hit x
    rw [hx] at hp
    exact ⟨x.2.2, hp ▸ Option.some_ne_none _⟩

/-- With the group at least as large as both index sets, a present entry
in every sandwich row and column suffices. No balance hypothesis on the
nonzero pattern is required. -/
theorem group_large [Infinite G] (P : L → I → Option G)
    (hi : #I ≤ #G) (hl : #L ≤ #G)
    (r : ∀ l, ∃ i, P l i ≠ none) (c : ∀ i, ∃ l, P l i ≠ none) : Solvable P := by
  have size : #(Cell I L G) = #G := by
    unfold Cell
    simp only [mk_prod, lift_id]
    rw [mul_eq_left (aleph0_le_mk G) hl (mk_ne_zero L),
        mul_eq_right (aleph0_le_mk G) hi (mk_ne_zero I)]
  obtain ⟨e⟩ := Cardinal.eq.mp size
  have row (l : L) : ∃ i p, P l i = some p := by
    obtain ⟨i, h⟩ := r l
    cases he : P l i with
    | none => exact False.elim (h he)
    | some p => exact ⟨i, p, he⟩
  have col (i : I) : ∃ l p, P l i = some p := by
    obtain ⟨l, h⟩ := c i
    cases he : P l i with
    | none => exact False.elim (h he)
    | some p => exact ⟨l, p, he⟩
  apply infinite_matching (Hit P)
  · intro x
    obtain ⟨j, p, hp⟩ := row x.2.2
    refine ⟨fun t => (j, e t, x.2.2),
      fun t => (x.1, x.2.1 * p * e t, x.2.2), ?_, ?_, fun _ => ⟨p, hp, rfl⟩⟩
    · intro a b h
      exact e.injective (congrArg (fun z : Cell I L G => z.2.1) h)
    · intro a b h
      exact e.injective (mul_left_cancel (a := x.2.1 * p)
        (congrArg (fun z : Cell I L G => z.2.1) h))
  · intro y
    obtain ⟨l, p, hp⟩ := col y.1
    refine ⟨fun t => (y.1, e t, l),
      fun t => (y.1, e t * p * y.2.1, y.2.2), ?_, ?_, fun _ => ⟨p, hp, rfl⟩⟩
    · intro a b h
      exact e.injective (congrArg (fun z : Cell I L G => z.2.1) h)
    · intro a b h
      have h' : e a * p * y.2.1 = e b * p * y.2.1 :=
        congrArg (fun z : Cell I L G => z.2.1) h
      exact e.injective (mul_right_cancel (mul_right_cancel h'))
  · intro z
    obtain ⟨j, p, hp⟩ := row z.2.2
    refine ⟨fun t => (z.1, e t, z.2.2),
      fun t => (j, (e t * p)⁻¹ * z.2.1, z.2.2), ?_, ?_, fun t => ⟨p, hp, ?_⟩⟩
    · intro a b h
      exact e.injective (congrArg (fun z : Cell I L G => z.2.1) h)
    · intro a b h
      have h' : (e a * p)⁻¹ * z.2.1 = (e b * p)⁻¹ * z.2.1 :=
        congrArg (fun z : Cell I L G => z.2.1) h
      exact e.injective (mul_right_cancel (inv_injective (mul_right_cancel h')))
    · exact Prod.ext rfl (Prod.ext (mul_inv_cancel_left (e t * p) z.2.1).symm rfl)

end InfiniteCM
