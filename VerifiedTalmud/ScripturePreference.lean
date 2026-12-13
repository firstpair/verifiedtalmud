import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 81b:1. Rav Pappa’s direct verse is preferred in the comparison with Rav Aha bar Yaakov’s analogy.
MODEL: Test the stated priority among available grounds. The question about the reverse choice remains unanswered in this paragraph. Let d mark a direct ground and a an available analogy.
-/
namespace Talmud.ScripturePreference
open Catalog

def test (v : Person) (d a : Prop) := (v=«rav-pappa» ∧ d) ∨ (v=«rav-aha-b-yaakov» ∧ a ∧ ¬d)

theorem criterion (d a : Prop) :
    (test «rav-pappa» d a ∨ test «rav-aha-b-yaakov» d a) ↔ (d ∨ a) ∧ ¬(test «rav-pappa» d a ∧ test «rav-aha-b-yaakov» d a) := by
  simp [test,«rav-pappa»,«rav-aha-b-yaakov»] at * <;> grind

theorem boundary (d a : Prop) (q : test «rav-aha-b-yaakov» d a) :
    test «rav-pappa» (¬d) a ∧ ¬test «rav-aha-b-yaakov» (¬d) a ∧ ¬test «rav-pappa» d (¬a) := by
  simp [test,«rav-pappa»,«rav-aha-b-yaakov»] at * <;> grind

end Talmud.ScripturePreference
