import InfiniteCM.Factors
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Restoring reduction to principal factors

The obstruction to restricting a permutation to each J-class is a two-sided
orbit that moves down through the principal ideals. If the classes are
finite, such an orbit contains a strictly descending chain indexed by ℤ.
-/

namespace InfiniteCM.Factors

universe u
variable {S : Type u} (op : S → S → S)

private theorem ideal_product (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (x y : S) :
    ideal op (op x y) ⊆ ideal op x ∧ ideal op (op x y) ⊆ ideal op y := by
  constructor
  · rintro z (rfl | ⟨a,rfl⟩ | ⟨b,rfl⟩ | ⟨a,b,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨y,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,y,(assoc a x y).symm⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨op y b,assoc x y b⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,op y b,by rw [← assoc a x y, assoc (op a x)]⟩))
  · rintro z (rfl | ⟨a,rfl⟩ | ⟨b,rfl⟩ | ⟨a,b,rfl⟩)
    · exact Or.inr (Or.inl ⟨x,rfl⟩)
    · exact Or.inr (Or.inl ⟨op a x,(assoc a x y).symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨x,b,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨op a x,b,by rw [assoc a x y]⟩))

/-- A nonconstant descending orbit of a permutation cannot repeat. -/
private theorem preserves
    (noChain : ¬ ∃ f : ℤ → S, Function.Injective f ∧
      (∀ n, ideal op (f (n+1)) ⊆ ideal op (f n)) ∧ ideal op (f 1) ⊂ ideal op (f 0))
    (e : Equiv.Perm S) (down : ∀ x, ideal op (e x) ⊆ ideal op x) :
    ∀ x, ideal op (e x) = ideal op x := by
  intro x
  by_contra moved
  let f (n : ℤ) := (e ^ n) x
  have step (n : ℤ) : ideal op (f (n+1)) ⊆ ideal op (f n) := by
    rw [show f (n+1) = e (f n) by
      unfold f
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]]
    exact down _
  have strict : ideal op (f 1) ⊂ ideal op (f 0) := by
    simpa [f] using Set.ssubset_iff_subset_ne.mpr ⟨down x, moved⟩
  have anti : Antitone (fun n => ideal op (f n)) := antitone_int_of_succ_le step
  have neq (i j : ℤ) (lt : i < j) (eq : f i = f j) : False := by
    have shift (n : ℤ) : (e ^ (-i)) (f n) = f (-i + n) := by
      unfold f
      rw [zpow_add, Equiv.Perm.mul_apply]
    have repeat0 := congrArg (fun a => (e ^ (-i)) a) eq
    change (e ^ (-i)) (f i) = (e ^ (-i)) (f j) at repeat0
    rw [shift, shift, neg_add_cancel] at repeat0
    apply strict.2
    rw [repeat0]
    exact anti (show (1:ℤ) ≤ -i+j by omega)
  refine noChain ⟨f, ?_, step, strict⟩
  intro i j eq
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact (neq i j lt eq).elim
  · rfl
  · exact (neq j i lt eq.symm).elim

/-- Excluding injective two-sided weak descents with a strict step suffices.
There is no cardinality restriction on the J-classes. -/
theorem factor_iff_no_weak_chain
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (noChain : ¬ ∃ f : ℤ → S, Function.Injective f ∧
      (∀ n, ideal op (f (n+1)) ⊆ ideal op (f n)) ∧ ideal op (f 1) ⊂ ideal op (f 0)) :
    HasCM op ↔ ∀ x, HasCM (factorOp op (ideal op x)) := by
  refine ⟨?_, of_all_factors op⟩
  rintro ⟨f,hf,hg⟩ x
  let F := Equiv.ofBijective f hf
  let T := Equiv.ofBijective (fun y => op y (f y)) hg
  have left := preserves op noChain T (fun y => (ideal_product op assoc y (f y)).1)
  have right := preserves op noChain (F.symm.trans T) (fun y => by
    change ideal op (op (F.symm y) (F (F.symm y))) ⊆ ideal op y
    rw [F.apply_symm_apply]
    exact (ideal_product op assoc _ _).2)
  have first (y : S) : ideal op (F y) = ideal op y := by
    have eq := right (F y)
    rw [Equiv.trans_apply, F.symm_apply_apply] at eq
    exact eq.symm.trans (left y)
  let I := ideal op x
  let a : Fiber op I ≃ Fiber op I := F.subtypeEquiv (fun y => by rw [first])
  let b : Fiber op I ≃ Fiber op I := T.subtypeEquiv (fun y => by rw [left])
  refine ⟨Equiv.optionCongr a, (Equiv.optionCongr a).bijective, ?_⟩
  have eq : (fun w => factorOp op I w (Equiv.optionCongr a w)) = Equiv.optionCongr b := by
    funext w
    cases w with
    | none => rfl
    | some y =>
      change factorOp op I (some y) (some (a y)) = some (b y)
      have stay : ideal op (op y.val (a y).val) = I := (b y).property
      simp only [factorOp, Option.elim_some, dif_pos stay]
      rfl
  exact eq.symm ▸ (Equiv.optionCongr b).bijective

/-- In a finite J-class, neither tail of an injective chain can stay
forever. Select the next strict step in each direction independently. -/
private theorem strict_subchain
    (finiteClass : ∀ x, Finite (Fiber op (ideal op x)))
    (f : ℤ → S) (inj : Function.Injective f)
    (step : ∀ n, ideal op (f (n+1)) ⊆ ideal op (f n)) :
    ∃ g : ℤ → S, ∀ n, ideal op (g (n+1)) ⊂ ideal op (g n) := by
  classical
  have anti : Antitone (fun n => ideal op (f n)) := antitone_int_of_succ_le step
  have exitClass (n : ℤ) (r : ℕ → ℤ) (hr : Function.Injective r) :
      ∃ k, ideal op (f (r k)) ≠ ideal op (f n) := by
    by_contra no
    have same (k) : ideal op (f (r k)) = ideal op (f n) :=
      Classical.byContradiction fun ne => no ⟨k, ne⟩
    let h : ℕ → Fiber op (ideal op (f n)) := fun k => ⟨f (r k), same k⟩
    have hh : Function.Injective h := fun _ _ e => hr (inj (congrArg Subtype.val e))
    letI := finiteClass (f n)
    letI := Finite.of_injective h hh
    exact not_finite ℕ
  have forward (n : ℤ) : ∃ m, ideal op (f m) ⊂ ideal op (f n) := by
    obtain ⟨k,hk⟩ := exitClass n (fun k => n+k) (by intro i j h; dsimp only at h; omega)
    exact ⟨n+k, Set.ssubset_iff_subset_ne.mpr ⟨anti (show n ≤ n+k by omega), hk⟩⟩
  have backward (n : ℤ) : ∃ m, ideal op (f n) ⊂ ideal op (f m) := by
    obtain ⟨k,hk⟩ := exitClass n (fun k => n-k) (by intro i j h; dsimp only at h; omega)
    exact ⟨n-k, Set.ssubset_iff_subset_ne.mpr ⟨anti (show n-k ≤ n by omega), hk.symm⟩⟩
  choose d hd using forward
  choose u hu using backward
  let pick : ℤ → ℤ := fun z =>
    Int.casesOn z (fun k => d^[k] 0) (fun k => u^[k+1] 0)
  refine ⟨fun n => f (pick n), ?_⟩
  intro n
  cases n with
  | ofNat n =>
    change ideal op (f (d^[n+1] 0)) ⊂ ideal op (f (d^[n] 0))
    rw [Function.iterate_succ_apply']
    exact hd _
  | negSucc n =>
    cases n with
    | zero => exact hu 0
    | succ k =>
      change ideal op (f (u^[k+1] 0)) ⊂ ideal op (f (u^[k+2] 0))
      rw [Function.iterate_succ_apply' u (k+1)]
      exact hu _

/-- The principal-factor criterion holds whenever every J-class is finite
and the principal ideals contain no strict chain indexed by the integers. -/
theorem factor_iff_no_strict_chain
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (finiteClass : ∀ x, Finite (Fiber op (ideal op x)))
    (noChain : ¬ ∃ f : ℤ → S, ∀ n, ideal op (f (n+1)) ⊂ ideal op (f n)) :
    HasCM op ↔ ∀ x, HasCM (factorOp op (ideal op x)) := by
  apply factor_iff_no_weak_chain op assoc
  rintro ⟨f, inj, step, _⟩
  exact noChain (strict_subchain op finiteClass f inj step)

end InfiniteCM.Factors
