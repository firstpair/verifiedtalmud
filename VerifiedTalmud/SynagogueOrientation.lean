import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 6b:18-19. Abaye limits Rav Huna’s criticism of prayer behind the synagogue to those not facing it.
MODEL: Compare the unrestricted wording with the qualification, holding the prayer context fixed.
-/
namespace Talmud.SynagogueOrientation
open Catalog

def test (v w : Person) (r b f : Prop) := v=«rav-huna» ∧ w=«abaye» ∧ (b ∧ (r → ¬f))

theorem criterion (b f : Prop) :
    test «rav-huna» «abaye» False b f ∧ ¬test «rav-huna» «abaye» True b f ↔ b ∧ f := by
  simp [test,«rav-huna»,«abaye»] at * <;> grind

theorem boundary (r f : Prop) :
    test «rav-huna» «abaye» r True f ∧ ¬test «rav-huna» «abaye» r False f ↔ ¬r ∨ ¬f := by
  simp [test,«rav-huna»,«abaye»] at * <;> grind

end Talmud.SynagogueOrientation
