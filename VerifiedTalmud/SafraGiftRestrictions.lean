import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 133a:11-13. Rav Yosef explains to Rav Safra why his rule about priestly gifts did not require accepting them.
MODEL: Use p for pressure on the giver and a for alternative means of eating. Treat the stated qualifications as necessary for invoking Rav Yosef’s permission. No other authority is modeled.
-/
namespace Talmud.SafraGiftRestrictions
open Catalog

def test (v w : Person) (p a : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rav-safra» ∧ (¬p ∧ ¬a)

theorem criterion (p a : Prop) :
    test «rav-yosef-b-chiyya» «rav-safra» False a ∧ ¬test «rav-yosef-b-chiyya» «rav-safra» p a ↔ p ∧ ¬a := by
  simp [test,«rav-yosef-b-chiyya»,«rav-safra»] at * <;> grind

theorem boundary (p a : Prop) :
    ¬test «rav-yosef-b-chiyya» «rav-safra» False a ∧ ¬test «rav-yosef-b-chiyya» «rav-safra» p False ↔ p ∧ a := by
  simp [test,«rav-yosef-b-chiyya»,«rav-safra»] at * <;> grind

end Talmud.SafraGiftRestrictions
