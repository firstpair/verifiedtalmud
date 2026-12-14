import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 83a:10. Rav Yosef locates acquisition in the declaration and Rav Nahman in the land itself.
MODEL: Compare the resulting transfer if a mere withdrawal of claims cannot convey the underlying land. No other transfer route is assumed.
-/
namespace Talmud.PropertyAcquisitionObject
open Catalog

def test (v : Person) (k a t : Prop) := v=«rav-yosef-b-chiyya» ∧ (t ↔ k ∧ a) ∨ v=«rav-nachman-b-yaakov» ∧ (t ↔ k)

theorem criterion (k a : Prop) :
    test «rav-yosef-b-chiyya» k a True ∧ test «rav-nachman-b-yaakov» k a True ↔ k ∧ a := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (k a t : Prop) :
    ¬(test «rav-yosef-b-chiyya» k a t ↔ test «rav-nachman-b-yaakov» k a t) ↔ k ∧ ¬a := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.PropertyAcquisitionObject
