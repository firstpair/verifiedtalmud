import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 79a:10-11. Abaye and Rav Pappa supply distinct signs in the maternal-identity discussion. The reply removes the observable clues.
MODEL: Track availability of voice or physical signs only, not the final lineage determination.
-/
namespace Talmud.MuleEvidence
open Catalog

def test (v : Person) (voice physical : Prop) := if v=«abaye» then voice else physical

theorem unresolved (v p : Prop) :
    ¬(test «abaye» v p ∨ test «rav-pappa» v p) ↔ ¬v ∧ ¬p := by
  simp [test,«abaye»,«rav-pappa»] at * <;> grind

theorem distinguish (v p : Prop) :
    ¬(test «abaye» v p ↔ test «rav-pappa» v p) ↔ (v ∧ ¬p) ∨ (p ∧ ¬v) := by
  simp [test,«abaye»,«rav-pappa»] at * <;> grind

end Talmud.MuleEvidence
