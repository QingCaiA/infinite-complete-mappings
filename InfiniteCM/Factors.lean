import InfiniteCM.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Lattice
import Mathlib.Tactic.Choose

/-!
# Principal factors and complete mappings

We use the zero-adjoined convention of Araújo et al., arXiv:2608.25092v1,
§4, including when the principal ideal already consists of one J-class.
The construction of a global complete mapping from local ones does not need
finiteness. The converse fails even for countable commutative inverse semigroups.
-/

namespace InfiniteCM.Factors

universe u v

section General

variable {S : Type u} (op : S → S → S)

/-- The principal two-sided ideal S¹ x S¹, expanding both optional identities. -/
def ideal (x : S) : Set S :=
  {y | y = x ∨ (∃ a, y = op a x) ∨ (∃ b, y = op x b) ∨ (∃ a b, y = op (op a x) b)}

/-- A J-class indexed by its principal ideal. Only realized indices occur as factors. -/
abbrev Fiber (I : Set S) := { x : S // ideal op x = I }

/-- Multiplication on the zero-adjoined J-class. The new zero is `none`. -/
noncomputable def factorOp (I : Set S) :
    Option (Fiber op I) → Option (Fiber op I) → Option (Fiber op I) :=
  fun a b => a.elim none fun x => b.elim none fun y => by
    classical
    exact if h : ideal op (op x.val y.val) = I then some ⟨_, h⟩ else none

private theorem remove_zero {A : Type u} (e : Option A ≃ Option A)
    (h : e none = none) (a : A) : some (e.removeNone a) = e (some a) := by
  apply e.removeNone_some
  cases he : e (some a) with
  | none => exact False.elim (Option.some_ne_none _ (e.injective (he.trans h.symm)))
  | some b => exact ⟨b, rfl⟩

/-- Inside one realized factor, both permutations fix zero. Restriction gives
two permutations of the class, and the chosen products stay in the class. -/
private theorem local_permutations (I : Set S) (h : HasCM (factorOp op I)) :
    ∃ f g : Fiber op I ≃ Fiber op I, ∀ x, op x.val (f x).val = (g x).val := by
  obtain ⟨f, hf, hg⟩ := h
  let F := Equiv.ofBijective f hf
  let G := Equiv.ofBijective (fun x => factorOp op I x (f x)) hg
  have hG : G none = none := by
    change factorOp op I none (f none) = none
    simp [factorOp]
  have hF : F none = none := by
    obtain ⟨x, hx⟩ := hf.surjective none
    have hx0 : G x = none := by
      change factorOp op I x (f x) = none
      rw [hx]
      cases x <;> simp [factorOp]
    have : x = none := G.injective (hx0.trans hG.symm)
    subst x
    exact hx
  refine ⟨F.removeNone, G.removeNone, fun x => ?_⟩
  have hp := remove_zero G hG x
  change some (G.removeNone x) = factorOp op I (some x) (F (some x)) at hp
  rw [← remove_zero F hF x] at hp
  simp only [factorOp, Option.elim_some] at hp
  split at hp
  · exact congrArg Subtype.val (Option.some.inj hp.symm)
  · contradiction

/-- The local-to-global implication of Theorem 4.4 for arbitrary cardinalities.
Even associativity is unnecessary for this implication with the displayed definitions. -/
theorem of_all_factors
    (h : ∀ x, HasCM (factorOp op (ideal op x))) : HasCM op := by
  classical
  have H (I : Set S) :
      ∃ f g : Fiber op I ≃ Fiber op I, ∀ x, op x.val (f x).val = (g x).val := by
    by_cases e : ∃ x, ideal op x = I
    · obtain ⟨x, rfl⟩ := e
      exact local_permutations op _ (h x)
    · exact ⟨Equiv.refl _, Equiv.refl _, fun x => False.elim (e ⟨x.val, x.property⟩)⟩
  choose f g hp using H
  let E := Equiv.sigmaFiberEquiv (ideal op)
  let F := (E.symm.trans (Equiv.sigmaCongrRight f)).trans E
  let G := (E.symm.trans (Equiv.sigmaCongrRight g)).trans E
  refine ⟨F, F.bijective, ?_⟩
  have he : (fun x => op x (F x)) = G := by
    funext x
    exact hp (ideal op x) ⟨x, rfl⟩
  rw [he]
  exact G.bijective

end General

/-- Associativity, commutativity, and the defining uniqueness of an inverse. -/
def CommInverse {S : Type u} (op : S → S → S) : Prop :=
  (∀ x y z, op (op x y) z = op x (op y z)) ∧
  (∀ x y, op x y = op y x) ∧
  ∀ x, ∃! y, op (op x y) x = x ∧ op (op y x) y = y

/-- C₂ with an absorbing zero adjoined. -/
noncomputable def zeroXor : Option Bool → Option Bool → Option Bool :=
  fun a b => a.elim none fun x => b.elim none fun y => some (x ^^ y)

theorem zeroXor_noCM : ¬ HasCM zeroXor := by
  rintro ⟨f, hf, hg⟩
  have distinct : ∀ a b, a ≠ b → f a ≠ f b ∧ zeroXor a (f a) ≠ zeroXor b (f b) :=
    fun _ _ ne => ⟨hf.injective.ne ne, hg.injective.ne ne⟩
  have h₁ := distinct none (some false) (by decide)
  have h₂ := distinct none (some true) (by decide)
  have h₃ := distinct (some false) (some true) (by decide)
  generalize f (some false) = a, f (some true) = b at h₁ h₂ h₃
  have h₄ : ∀ a b : Option Bool,
      none ≠ zeroXor (some false) a → none ≠ zeroXor (some true) b →
      a ≠ b → zeroXor (some false) a ≠ zeroXor (some true) b → False := by decide
  exact h₄ a b h₁.2 h₂.2 h₃.1 h₃.2

section Fibers

variable {L : Type u} [SemilatticeInf L]

/-- The direct product of a meet-semilattice with the group C₂. -/
noncomputable def mul (x y : L × Bool) : L × Bool := (x.1 ⊓ y.1, x.2 ^^ y.2)

theorem comm_inverse : CommInverse (mul (L := L)) := by
  refine ⟨fun x y z => ?_, fun x y => ?_, fun x => ?_⟩
  · exact Prod.ext (inf_assoc x.1 y.1 z.1) (Bool.xor_assoc _ _ _)
  · exact Prod.ext (inf_comm x.1 y.1) (Bool.xor_comm _ _)
  · refine ⟨x, by simp [mul], ?_⟩
    rintro y ⟨h, k⟩
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      have k₁ := congrArg Prod.fst k
      change x.1 ⊓ y.1 ⊓ x.1 = x.1 at h₁
      change y.1 ⊓ x.1 ⊓ y.1 = y.1 at k₁
      exact le_antisymm (le_trans k₁.ge (inf_le_left.trans inf_le_right))
        (le_trans h₁.ge (inf_le_left.trans inf_le_right))
    · have h₂ : ((x.2 ^^ y.2) ^^ x.2) = x.2 := congrArg Prod.snd h
      exact (show ∀ a b : Bool, ((a ^^ b) ^^ a) = a → b = a by decide) _ _ h₂

theorem mem_ideal (x y : L × Bool) :
    y ∈ ideal mul x ↔ y.1 ≤ x.1 := by
  constructor
  · rintro (rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact le_rfl
    · exact inf_le_right
    · exact inf_le_left
    · exact inf_le_left.trans inf_le_right
  · intro h
    refine Or.inr (Or.inl ⟨(y.1, y.2 ^^ x.2), ?_⟩)
    simp [mul, inf_eq_left.mpr h]

/-- Exactly one Green J-class for every level of the semilattice. -/
theorem same_class (x y : L × Bool) :
    ideal mul x = ideal mul y ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact le_antisymm ((mem_ideal y x).mp (h ▸ (mem_ideal x x).mpr le_rfl))
      ((mem_ideal x y).mp (h.symm ▸ (mem_ideal y y).mpr le_rfl))
  · intro h
    ext z
    rw [mem_ideal, mem_ideal, h]

noncomputable def levelEquiv (x : L × Bool) : Fiber mul (ideal mul x) ≃ Bool where
  toFun y := y.val.2
  invFun b := ⟨(x.1, b), (same_class _ _).mpr rfl⟩
  left_inv y := Subtype.ext (Prod.ext ((same_class _ _).mp y.property).symm rfl)
  right_inv _ := rfl

noncomputable def factorEquiv (x : L × Bool) : Option (Fiber mul (ideal mul x)) ≃ Option Bool :=
  Equiv.optionCongr (levelEquiv x)

/-- Every factor is isomorphic, including its zero, to the same three-element semigroup. -/
theorem factorEquiv_mul (x : L × Bool) (a b : Option (Fiber mul (ideal mul x))) :
    factorEquiv x (factorOp mul (ideal mul x) a b) =
    zeroXor (factorEquiv x a) (factorEquiv x b) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      have h : ideal mul (mul a.val b.val) = ideal mul x := by
        rw [same_class]
        change a.val.1 ⊓ b.val.1 = x.1
        rw [(same_class _ _).mp a.property, (same_class _ _).mp b.property, inf_idem]
      simp only [factorOp, Option.elim_some, dif_pos h]
      rfl

theorem all_factors_fail (x : L × Bool) :
    ¬ HasCM (factorOp mul (ideal mul x)) := by
  rintro ⟨f, hf, hg⟩
  let e := factorEquiv x
  apply zeroXor_noCM
  refine ⟨e ∘ f ∘ e.symm, e.bijective.comp (hf.comp e.symm.bijective), ?_⟩
  have he : (fun y => zeroXor y ((e ∘ f ∘ e.symm) y)) =
      e ∘ (fun t => factorOp mul (ideal mul x) t (f t)) ∘ e.symm := by
    funext y
    simp only [Function.comp_apply, e, factorEquiv_mul, Equiv.apply_symm_apply]
  rw [he]
  exact e.bijective.comp (hg.comp e.symm.bijective)

end Fibers

section Witness

/-- Residue, including for negative levels. -/
noncomputable def parity (n : ℤ) : Bool := decide (n % 2 = 1)

private theorem parity_up (n : ℤ) : parity (n + 1) = !parity n := by
  unfold parity
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private theorem parity_down (n : ℤ) : parity (n - 1) = !parity n := by
  unfold parity
  apply Bool.eq_iff_iff.mpr
  simp
  omega

/-- The two rows at each integer are sent to adjacent levels. -/
noncomputable def shift (x : ℤ × Bool) : ℤ × Bool :=
  if x.2 then (x.1 - 1, !parity x.1) else (x.1 + 1, parity x.1)

noncomputable def unshift (x : ℤ × Bool) : ℤ × Bool :=
  if x.2 = parity x.1 then (x.1 + 1, true) else (x.1 - 1, false)

noncomputable def unproduct (x : ℤ × Bool) : ℤ × Bool :=
  if x.2 = parity x.1 then (x.1, false) else (x.1 + 1, true)

theorem selected_product (n : ℤ) (b : Bool) :
    mul (n, b) (shift (n, b)) = (if b then n - 1 else n, parity n) := by
  have hu : n ⊓ (n + 1) = n := inf_eq_left.mpr (by omega)
  have hd : n ⊓ (n - 1) = n - 1 := inf_eq_right.mpr (by omega)
  cases b <;> simp [shift, mul, hu, hd]

theorem shift_bijective : Function.Bijective shift := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨unshift, ?_, ?_⟩
  · rintro ⟨n, b⟩
    cases b <;> simp [shift, unshift, parity_down, parity_up]
  · rintro ⟨n, b⟩
    cases b <;> cases h : parity n <;> simp [unshift, shift, parity_down, parity_up, h]

theorem product_bijective : Function.Bijective (fun x => mul x (shift x)) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨unproduct, ?_, ?_⟩
  · rintro ⟨n, b⟩
    cases b <;> simp [selected_product, unproduct, parity_down]
  · rintro ⟨n, b⟩
    cases b <;> cases h : parity n <;> simp [unproduct, h, selected_product, parity_up]

theorem integer_hasCM : HasCM (mul (L := ℤ)) :=
  ⟨shift, shift_bijective, product_bijective⟩

end Witness

/-- A greatest level prevents a complete mapping. Both outputs at that level
require both operands there, and distinct bits in each slot yield equal XORs. -/
theorem greatest_noCM {L : Type u} [SemilatticeInf L] (t : L) (ht : ∀ x, x ≤ t) :
    ¬ HasCM (mul (L := L)) := by
  rintro ⟨f, hf, hg⟩
  obtain ⟨x, hx⟩ := hg.surjective (t, false)
  obtain ⟨y, hy⟩ := hg.surjective (t, true)
  have level (a : L × Bool) (b : Bool) (h : mul a (f a) = (t, b)) :
      a.1 = t ∧ (f a).1 = t := by
    have ha : a.1 ⊓ (f a).1 = t := congrArg Prod.fst h
    exact ⟨le_antisymm (ht _) (le_trans ha.ge inf_le_left),
           le_antisymm (ht _) (le_trans ha.ge inf_le_right)⟩
  obtain ⟨hx₁, hx₂⟩ := level _ _ hx
  obtain ⟨hy₁, hy₂⟩ := level _ _ hy
  have ne : x ≠ y := by
    intro h
    subst y
    exact Bool.false_ne_true (congrArg Prod.snd (hx.symm.trans hy))
  have ne₁ : x.2 ≠ y.2 := fun h => ne (Prod.ext (hx₁.trans hy₁.symm) h)
  have ne₂ : (f x).2 ≠ (f y).2 :=
    fun h => ne (hf.injective (Prod.ext (hx₂.trans hy₂.symm) h))
  have he : ∀ a b c d : Bool, a ≠ c → b ≠ d → (a ^^ b) = (c ^^ d) := by decide
  have heq : mul x (f x) = mul y (f y) := by
    exact Prod.ext ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)
      (he _ _ _ _ ne₁ ne₂)
  exact ne (hg.injective heq)

theorem twin_noCM : ¬ HasCM (mul (L := ℕᵒᵈ)) :=
  greatest_noCM (OrderDual.toDual (0 : ℕ)) (fun x => Nat.zero_le (OrderDual.ofDual x))

/-- The two requirements for matching the *unlabelled family* of factors
with multiplicity. A bijection of the carriers identifies the class partitions.
Each corresponding pair of factors is isomorphic. We impose no compatibility
on the relative positions of different J-classes in the ideal order. -/
def MatchedFactors {S : Type u} {T : Type v}
    (op : S → S → S) (op' : T → T → T) : Prop :=
  ∃ E : S ≃ T,
    (∀ x y, ideal op x = ideal op y ↔ ideal op' (E x) = ideal op' (E y)) ∧
    ∀ x, ∃ e : Option (Fiber op (ideal op x)) ≃ Option (Fiber op' (ideal op' (E x))),
      e none = none ∧
        ∀ a b, e (factorOp op (ideal op x) a b) = factorOp op' (ideal op' (E x)) (e a) (e b)

/-- A bijection between level sets need not respect the order to match the factors. -/
theorem match_of_equiv {L : Type u} {M : Type v} [SemilatticeInf L] [SemilatticeInf M]
    (e : L ≃ M) : MatchedFactors (mul (L := L)) (mul (L := M)) := by
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  refine ⟨E, fun x y => ?_, fun x => ?_⟩
  · rw [same_class, same_class]
    exact e.injective.eq_iff.symm
  · refine ⟨(factorEquiv x).trans (factorEquiv (E x)).symm, rfl, fun a b => ?_⟩
    apply (factorEquiv (E x)).injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, factorEquiv_mul]

theorem twins_match : MatchedFactors (mul (L := ℤ)) (mul (L := ℕᵒᵈ)) :=
  match_of_equiv (Denumerable.eqv ℤ : ℤ ≃ ℕ)

/-- A counterexample to the global-to-local implication. Not a single
principal factor admits a complete mapping. -/
theorem counterexample :
    Countable (ℤ × Bool) ∧ Infinite (ℤ × Bool) ∧
    CommInverse (mul (L := ℤ)) ∧ HasCM (mul (L := ℤ)) ∧
    ∀ x : ℤ × Bool, ¬ HasCM (factorOp mul (ideal mul x)) :=
  ⟨inferInstance, inferInstance, comm_inverse, integer_hasCM, all_factors_fail⟩

/-- Thus even knowledge of all principal factors up to isomorphism, including
multiplicities, does not determine the answer in the countably infinite case. -/
theorem same_factors_different_outcomes :
    ∃ (S T : Type) (op : S → S → S) (op' : T → T → T),
      Countable S ∧ Infinite S ∧ Countable T ∧ Infinite T ∧
      CommInverse op ∧ CommInverse op' ∧ MatchedFactors op op' ∧
      (∀ x, ¬ HasCM (factorOp op (ideal op x))) ∧
      (∀ y, ¬ HasCM (factorOp op' (ideal op' y))) ∧ HasCM op ∧ ¬ HasCM op' :=
  ⟨ℤ × Bool, ℕᵒᵈ × Bool, mul, mul, inferInstance, inferInstance,
   inferInstanceAs (Countable (ℕ × Bool)),
   inferInstanceAs (Infinite (ℕ × Bool)), comm_inverse, comm_inverse,
   twins_match, all_factors_fail,
   all_factors_fail, integer_hasCM, twin_noCM⟩

end InfiniteCM.Factors
