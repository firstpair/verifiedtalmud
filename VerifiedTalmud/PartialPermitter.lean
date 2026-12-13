import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 41b:5-6. Rabbi Meir counts either component for the disputed consequence. The Sages require the whole permitting factor.
MODEL: Assume all other requirements fixed and no conflicting intention.
-/
namespace Talmud.PartialPermitter
open Catalog

def test (v : Person) (handful incense : Prop) := v=«rabbi-meir» ∧ (handful ∨ incense)

theorem gap (h i : Prop) :
    (test «rabbi-meir» h i ∧ ¬(h ∧ i)) ↔ ¬(h ↔ i) := by
  simp [test] at * <;> grind

theorem resilience (h i : Prop) :
    (test «rabbi-meir» h False ∧ test «rabbi-meir» False i) ↔ h ∧ i := by
  simp [test] at * <;> grind

end Talmud.PartialPermitter
