import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 9:6:4. Rabbi Ḥiyya bar Yosef presumes signatories signed for a competent seller. The rival demand for proof is later denied by its alleged speaker.
MODEL: Compare a signed presumption with a separate proof requirement, without assigning the contested statement.
-/
namespace Talmud.DocumentCapacityBurden
open Catalog

def test (v : Person) (s e p : Prop) := v=«rav-hiyya-b-yosef» ∧ (s ∧ (p → e))

theorem criterion (s e : Prop) :
    test «rav-hiyya-b-yosef» s e False ∧ ¬test «rav-hiyya-b-yosef» s e True ↔ s ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (s p : Prop) :
    test «rav-hiyya-b-yosef» s True p ∧ ¬test «rav-hiyya-b-yosef» s False p ↔ s ∧ p := by
  simp [test] at * <;> grind

end Talmud.DocumentCapacityBurden
