import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 23a:11. Rav Mari invokes smoke and Rav Zevid the privy to limit the no-prescription objection.
MODEL: Compare which of the two stated exceptions can answer a claim in a particular case. Do not assume either authority denies the other exception. Smoke and privy can coincide.
-/
namespace Talmud.PrescriptiveNuisanceScope
open Catalog

def test (v : Person) (s p : Prop) := (v=«rav-mari» ∧ s) ∨ (v=«rav-zevid» ∧ p)

theorem criterion (s p : Prop) :
    (test «rav-mari» s p ∨ test «rav-zevid» s p) ∧ ¬(test «rav-mari» s p ∧ test «rav-zevid» s p) ↔ ¬(s ↔ p) := by
  simp [test,«rav-mari»,«rav-zevid»] at * <;> grind

theorem boundary (p : Prop) :
    (test «rav-mari» True p ∨ test «rav-zevid» True p) ∧ ¬(test «rav-mari» False p ∨ test «rav-zevid» False p) ↔ ¬p := by
  simp [test,«rav-mari»,«rav-zevid»] at * <;> grind

end Talmud.PrescriptiveNuisanceScope
