import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 104a:8-9. Rav Yosef argues from the table restriction against a decree protecting a second decree.
MODEL: Reconstruct the initial argument only, requiring a table restriction solely to prevent this eating, and excluding stacked decrees.
-/
namespace Talmud.DoubleFence
open Catalog

def test (v : Person) (table direct torah : Prop) := v=«rav-yosef-b-chiyya» ∧ (table ∧ direct → torah)

theorem force (t d : Prop) :
    ¬test «rav-yosef-b-chiyya» t d False ↔ t ∧ d := by
  simp [test] at * <;> grind

theorem escape (t d : Prop) (h : test «rav-yosef-b-chiyya» t d False) :
    (t → ¬d) ∧ (d → ¬t) := by
  simp [test] at * <;> grind

end Talmud.DoubleFence
