import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 15a:12-13. Rav Yosef’s reading limits how far the comparison can extend to greetings.
MODEL: With the initial greeting prohibition given, require the parallel prohibition only if the comparison includes this topic. Hold a separate shared feature fixed.
-/
namespace Talmud.GreetingComparisonScope
open Catalog

def test (v : Person) (c g : Prop) := v=«rav-yosef-b-chiyya» ∧ ((c → g))

theorem criterion (c g : Prop) (h : test «rav-yosef-b-chiyya» c g) :
    (¬g → ¬c) ∧ (test «rav-yosef-b-chiyya» c (¬g) ↔ ¬c) := by
  simp [test] at * <;> grind

theorem boundary (g : Prop) :
    test «rav-yosef-b-chiyya» False g ∧ ¬test «rav-yosef-b-chiyya» True g ↔ ¬g := by
  simp [test] at * <;> grind

end Talmud.GreetingComparisonScope
