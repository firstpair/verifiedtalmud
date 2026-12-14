import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 151b:1-3. Rav Nahman finds a gift revocable from the testimony of anticipated death despite reservation and formal acquisition.
MODEL: Hold recovery fixed. Test the argument that reservation and acquisition suffice for finality against the case in which both are present but a death-related motive is established.
-/
namespace Talmud.RecoveryGiftOverride
open Catalog

def test (v : Person) (r a d : Prop) := v=«rav-nachman-b-yaakov» ∧ (r ∧ a ∧ ¬d)

theorem criterion (r a d : Prop) :
    r ∧ a ∧ ¬test «rav-nachman-b-yaakov» r a d ↔ r ∧ a ∧ d := by
  simp [test] at * <;> grind

theorem boundary (r a d : Prop) (_h : ¬test «rav-nachman-b-yaakov» r a d) :
    test «rav-nachman-b-yaakov» r a False ↔ r ∧ a := by
  simp [test] at * <;> grind

end Talmud.RecoveryGiftOverride
