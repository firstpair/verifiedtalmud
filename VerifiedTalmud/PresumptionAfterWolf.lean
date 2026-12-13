import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 9a:10-13. Rabbi Abba asks Rav Huna about returned organs with holes after a wolf took them.
MODEL: Isolate the evidentiary change. Once valid slaughter is known, only established prior defect defeats permission. Compare to a hypothetical stricter rule that also treats a suspicious later sign as sufficient.
-/
namespace Talmud.PresumptionAfterWolf
open Catalog

def test (v w : Person) (r s k d : Prop) := v=«rabbi-abba» ∧ w=«rav-huna» ∧ (k ∧ ¬d ∧ (r → ¬s))

theorem criterion (s k d : Prop) :
    test «rabbi-abba» «rav-huna» False s k d ∧ ¬test «rabbi-abba» «rav-huna» True s k d ↔ k ∧ s ∧ ¬d := by
  simp [test,«rabbi-abba»,«rav-huna»] at * <;> grind

theorem boundary (s k d : Prop) (q : ¬test «rabbi-abba» «rav-huna» False s k d) :
    ¬test «rabbi-abba» «rav-huna» True False k d ∧ (k → d) := by
  simp [test,«rabbi-abba»,«rav-huna»] at * <;> grind

end Talmud.PresumptionAfterWolf
