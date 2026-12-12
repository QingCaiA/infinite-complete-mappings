import InfiniteCM.Classification

/-! Examples separating the countable criterion from two simpler tests. -/
namespace InfiniteCM.Examples
open Cardinal
variable (G : Type) [Group G]

noncomputable def cross (l i : ℕ) : Option G := if l = 0 ∨ i = 0 then some 1 else none

theorem cross_support :
    (∀ l, ∃ i, cross G l i ≠ none) ∧ (∀ i, ∃ l, cross G l i ≠ none) :=
  ⟨fun _ => ⟨0, by simp [cross]⟩, fun _ => ⟨0, by simp [cross]⟩⟩

theorem cross_iff : HasCM (reesZero (cross G)) ↔ Infinite G := by
  constructor
  · intro h
    by_contra nf
    haveI : Finite G := not_infinite_iff_finite.mp nf
    obtain ⟨l, hl, i, hi, hp⟩ := ((InfiniteCM.countable _).mp h).2.2
      {0} {0} (Set.finite_singleton _) (Set.finite_singleton _)
    simp only [Set.mem_singleton_iff] at hl hi
    simp [cross, hl, hi] at hp
  · intro hg
    have hn : #ℕ ≤ #G := (mk_eq_aleph0 ℕ).le.trans (aleph0_le_mk G)
    exact (zero_iff _).mpr
      (group_large _ hn hn (cross_support G).1 (cross_support G).2)

noncomputable def fork (l i : ℕ) : Option G := if i = l - 1 then some 1 else none

theorem fork_no_injection :
    ¬ ∃ u : ℕ → ℕ, Function.Injective u ∧ ∀ l, fork G l (u l) ≠ none := by
  rintro ⟨u, hu, h⟩
  have hu' (l) : u l = l - 1 := by
    by_contra ne
    exact h l (if_neg ne)
  exact Nat.zero_ne_one (hu ((hu' 0).trans (hu' 1).symm))

theorem fork_hasCM [Finite G] : HasCM (reesZero (fork G)) := by
  apply (InfiniteCM.countable _).mpr
  refine ⟨fun l => ⟨l-1, by simp [fork]⟩, fun i => ⟨i+1, by simp [fork]⟩, ?_⟩
  intro A B hA hB
  have small := (hA.image (fun l => l-1)).union hB
  obtain ⟨n, _, hn⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ ((fun l => l-1) '' A ∪ B) from
    fun h => Set.infinite_univ (small.subset h))
  exact ⟨n+1, fun ha => hn (.inl ⟨n+1, ha, Nat.add_sub_cancel n 1⟩), n,
    fun hb => hn (.inr hb), by simp [fork]⟩

end InfiniteCM.Examples
