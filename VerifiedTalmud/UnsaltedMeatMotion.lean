import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 128a:16. Rav Huna and Rav Hisda differ about unsalted meat.
MODEL: For two meat pieces ask whether both may be moved on this ground, varying salting independently.
-/
namespace Talmud.UnsaltedMeatMotion
open Catalog

def test (v : Person) (a b : Prop) := v=«rav-huna» ∨ v=«rav-chisda» ∧ a ∧ b

theorem criterion (a b : Prop) :
    test «rav-huna» a b ∧ ¬test «rav-chisda» a b ↔ ¬a ∨ ¬b := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (a b : Prop) :
    ¬test «rav-chisda» a b ∧ (test «rav-chisda» True b ∨ test «rav-chisda» a True) ↔ ¬(a ↔ b) := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.UnsaltedMeatMotion
