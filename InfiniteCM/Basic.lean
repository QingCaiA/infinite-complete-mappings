import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Function.Basic

/-! Complete mappings, explicitly parameterized by the multiplication. -/
namespace InfiniteCM

universe u

def HasCM {S : Type u} (op : S → S → S) : Prop :=
  ∃ f : S → S, Function.Bijective f ∧ Function.Bijective (fun x => op x (f x))

end InfiniteCM
