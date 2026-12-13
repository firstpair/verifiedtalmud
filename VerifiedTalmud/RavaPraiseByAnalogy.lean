import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 63b:6. Rava derives praise on either a literal or a figurative reading of Proverbs.
MODEL: For the positive verse let l indicate a literal reading, p praise, and m the comparison with Torah. A literal reading entails praise directly, the alternative establishes the comparison and uses its evaluative force.
-/
namespace Talmud.RavaPraiseByAnalogy
open Catalog

def test (v : Person) (l p m : Prop) := v=«rava» ∧ ((l → p) ∧ (¬l → m) ∧ (m → p))

theorem criterion (l p m : Prop) (q : test «rava» l p m) :
    p ∧ (¬m → l) := by
  simp [test] at * <;> grind

theorem boundary (p m : Prop) :
    test «rava» True p m ∧ test «rava» False p m ↔ p ∧ m := by
  simp [test] at * <;> grind

end Talmud.RavaPraiseByAnalogy
