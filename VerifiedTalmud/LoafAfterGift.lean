import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 34b:2-3. Rav Ḥiyya bar Avin asks whether the loaf restriction survives a gift. Rava affirms that it does.
MODEL: Restrict to retained ownership or a completed gift to the addressee. The ownership-only hypothesis is an alternative in the question, not a ruling of the questioner.
-/
namespace Talmud.LoafAfterGift
open Catalog

def test (v : Person) (questioner : Person) (retained gifted : Prop) := v=«rava» ∧ questioner=«rav-hiyya-b-avin» ∧ (retained ∨ gifted)

theorem gap (r g : Prop) :
    (test «rava» «rav-hiyya-b-avin» r g ∧ ¬r) ↔ g ∧ ¬r := by
  simp [test,«rava»,«rav-hiyya-b-avin»] at * <;> grind

theorem exhaust (r g : Prop) (h : ¬(r ↔ g)) :
    test «rava» «rav-hiyya-b-avin» r g ∧ (¬r ↔ g) := by
  simp [test,«rava»,«rav-hiyya-b-avin»] at * <;> grind

end Talmud.LoafAfterGift
