import InfiniteCM.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Triples in the nonzero part of a Rees matrix semigroup. -/
namespace InfiniteCM
universe u
variable {I L G : Type u} [Group G]

def Hit (P : L → I → Option G) (x y z : I × G × L) : Prop :=
  ∃ p : G, P x.2.2 y.1 = some p ∧ z = (x.1, x.2.1 * p * y.2.1, y.2.2)

def Solvable (P : L → I → Option G) : Prop :=
  ∃ f g : I × G × L → I × G × L,
    Function.Bijective f ∧ Function.Bijective g ∧ ∀ x, Hit P x (f x) (g x)

end InfiniteCM
