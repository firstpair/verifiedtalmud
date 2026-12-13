import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:2:7. Rabbi Jonah’s students reconsider whether divorce took effect during the conditional period.
MODEL: Reconstruct the students’ objection under a bridge b that an effective divorce d presupposes a status requiring a bill at expiry. Flag e records departure without such a bill after thirty days.
-/
namespace Talmud.ConditionalDocumentTension
open Catalog

def test (v : Person) (d e b : Prop) := v=«rabbi-yonah» ∧ ((b → d → ¬e))

theorem criterion (d b : Prop) :
    test «rabbi-yonah» d True b ↔ ¬d ∨ ¬b := by
  simp [test] at * <;> grind

theorem boundary (d e : Prop) :
    test «rabbi-yonah» d e False ∧ ¬test «rabbi-yonah» d e True ↔ d ∧ e := by
  simp [test] at * <;> grind

end Talmud.ConditionalDocumentTension
