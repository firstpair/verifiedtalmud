import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 113a:10-11. Rabbi extends return beyond land to conspicuous goods and Rav answers the question of household use.
MODEL: Read Rav’s proverb as extending the obligation per the English rendering. Compare affirmative examples, not a general test for all movables.
-/
namespace Talmud.VisibleInheritanceExtension
open Catalog

def test (v : Person) (l p q : Prop) := (v=«rabi» ∧ (l ∨ p)) ∨ (v=«rav» ∧ (l ∨ p ∨ q))

theorem criterion (l p q : Prop) :
    test «rav» l p q ∧ ¬test «rabi» l p q ↔ ¬l ∧ ¬p ∧ q := by
  simp [test,«rabi»,«rav»] at * <;> grind

theorem boundary (l p q : Prop) (_h : test «rav» l p q) :
    test «rabi» l p q ↔ test «rav» l p False := by
  simp [test,«rabi»,«rav»] at * <;> grind

end Talmud.VisibleInheritanceExtension
