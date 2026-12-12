import InfiniteCM.Grid

/-!
# Necessary capacity bounds for a balanced Rees matrix

If there were too few row labels still incident with columns outside a
small set J, each first coordinate would need at least one second factor
using J, even with the third coordinates restricted to a small test set.
There would then be too few second factors to go around.
-/

namespace InfiniteCM
open Cardinal Set
universe u

theorem room_of_solvable {I L G : Type u} [Group G] [Infinite I]
    {P : L → I → Option G} (hl : #L = #I) (hg : #G < #I)
    (h : Solvable P) : Room P := by
  classical
  obtain ⟨f, z, hf, hz, hh⟩ := h
  let e := Equiv.ofBijective z hz
  intro J hJ c hc
  obtain ⟨μ⟩ := (Cardinal.le_def c.out L).mp (by rw [mk_out, hl]; exact hc.le)
  let x (i : I) (t : c.out) := e.symm (i,1,μ t)
  let y (i : I) (t : c.out) := f (x i t)
  have xz (i : I) (t : c.out) : z (x i t) = (i,1,μ t) := e.apply_symm_apply _
  have xy (i : I) (t : c.out) :
      (x i t).1 = i ∧ (y i t).2.2 = μ t ∧ P (x i t).2.2 (y i t).1 ≠ none := by
    obtain ⟨p, hp, hp'⟩ := hh (x i t)
    rw [xz] at hp'
    exact ⟨(Prod.mk.inj hp').1.symm, (Prod.mk.inj (Prod.mk.inj hp').2).2.symm,
      by rw [show P (x i t).2.2 (y i t).1 = some p from hp]; exact Option.some_ne_none _⟩
  let S := {w : L × G // ∃ j, j ∉ J ∧ P w.1 j ≠ none}
  by_contra small
  have one (i : I) : ∃ t, (y i t).1 ∈ J := by
    by_contra no
    let label : c.out → S := fun t =>
      ⟨((x i t).2.2, (x i t).2.1), (y i t).1, fun h => no ⟨t,h⟩, (xy i t).2.2⟩
    have inj : Function.Injective label := by
      intro t t' eq
      have a : ((x i t).2.2, (x i t).2.1) = ((x i t').2.2, (x i t').2.1) :=
        congrArg (fun w : S => w.val) eq
      have same : x i t = x i t' := Prod.ext
        ((xy i t).1.trans (xy i t').1.symm)
        (Prod.ext (Prod.mk.inj a).2 (Prod.mk.inj a).1)
      have b := congrArg z same
      rw [xz, xz] at b
      exact μ.injective (Prod.mk.inj (Prod.mk.inj b).2).2
    exact small ((mk_out c).symm.le.trans (mk_le_of_injective inj))
  choose t ht using one
  let target : I → J × G × c.out := fun i =>
    (⟨(y i (t i)).1, ht i⟩, (y i (t i)).2.1, t i)
  have unique : Function.Injective target := by
    intro i j eq
    have a := congrArg (fun w : J × G × c.out => (w.1.val, w.2.1, μ w.2.2)) eq
    have same : y i (t i) = y j (t j) := by
      apply Prod.ext (Prod.mk.inj a).1
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj a).2).1
        ((xy i (t i)).2.1.trans ((Prod.mk.inj (Prod.mk.inj a).2).2.trans
          (xy j (t j)).2.1.symm))
    have r := hf.1 same
    exact (xy i (t i)).1.symm.trans ((congrArg Prod.fst r).trans (xy j (t j)).1)
  have size : #(J × G × c.out) < #I := by
    simp only [mk_prod, lift_id, mk_out]
    exact mul_lt_of_lt (aleph0_le_mk I) hJ (mul_lt_of_lt (aleph0_le_mk I) hg hc)
  exact not_le_of_gt size (mk_le_of_injective unique)

theorem full_room {I L G : Type u} [Group G] [Infinite I]
    (P : L → I → G) (hl : #L = #I) : Room (fun l i => some (P l i)) := by
  intro J hJ c hc
  have out : ∃ i, i ∉ J := by
    by_contra no
    exact not_le_of_gt hJ (mk_le_of_injective
      (f := fun i : I => (⟨i, Classical.byContradiction fun hn => no ⟨i,hn⟩⟩ : J))
      fun _ _ eq => congrArg Subtype.val eq)
  obtain ⟨j,hj⟩ := out
  refine (hc.le.trans hl.symm.le).trans (mk_le_of_injective
    (f := fun l : L => (⟨(l,1), j, hj, Option.some_ne_none _⟩ :
      {w : L × G // ∃ i, i ∉ J ∧ some (P w.1 i) ≠ none})) ?_)
  exact fun _ _ eq => congrArg (fun w => w.val.1) eq

theorem room_countable_iff {I L G : Type u} [Group G] [Countable I] [Infinite I]
    [Finite G] (P : L → I → Option G) :
    Room P ↔ ∀ (A : Set L) (B : Set I), A.Finite → B.Finite →
      ∃ l, l ∉ A ∧ ∃ i, i ∉ B ∧ P l i ≠ none := by
  classical
  constructor
  · intro room A B hA hB
    by_contra no
    let S := {w : L × G // ∃ i, i ∉ B ∧ P w.1 i ≠ none}
    have incl (w : S) : w.val.1 ∈ A := by
      by_contra out
      exact no ⟨w.val.1, out, w.property⟩
    have le : #S ≤ #(A × G) := by
      refine mk_le_of_injective
        (f := fun w : S => ((⟨w.val.1, incl w⟩ : A), w.val.2)) ?_
      intro w w' eq
      exact Subtype.ext (congrArg (fun t : A × G => (t.1.val, t.2)) eq)
    have lt : #S < ℵ₀ := by
      apply le.trans_lt
      rw [mk_prod, lift_id, lift_id]
      exact mul_lt_aleph0 (lt_aleph0_iff_set_finite.mpr hA) (lt_aleph0_of_finite G)
    exact not_le_of_gt (Order.lt_succ #S)
      (room B (by rw [mk_eq_aleph0 I]; exact lt_aleph0_iff_set_finite.mpr hB)
        _ (by rw [mk_eq_aleph0 I]; exact isSuccLimit_aleph0.succ_lt lt))
  · intro out B hB c hc
    rw [mk_eq_aleph0 I] at hB hc
    refine hc.le.trans (le_of_not_gt fun small => ?_)
    have hf := lt_aleph0_iff_subtype_finite.mp small
    obtain ⟨l, hl, i, hi, hp⟩ := out _ B (hf.image Prod.fst)
      (lt_aleph0_iff_set_finite.mp hB)
    exact hl ⟨(l,1), ⟨i, hi, hp⟩, rfl⟩

end InfiniteCM
