import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 33b:4-5. Rabbi Zeira reports Rav Hisda’s soft and hard distinction for fragrance after the baraita distinguishes a toothpick.
MODEL: Model permission p and liability l on breaking fragrant wood. Restrict toothpick cases to hard material, leaving the unmentioned soft case open.
-/
namespace Talmud.SpiceCuttingClassification
open Catalog

def test (v w : Person) (h t p l : Prop) := v=«rav-zera» ∧ w=«rav-chisda» ∧ ((t → h) ∧ (p ↔ ¬h) ∧ (l ↔ h ∧ t))

theorem criterion (h t p l : Prop) (q : test «rav-zera» «rav-chisda» h t p l) :
    (¬p ∧ ¬l ↔ h ∧ ¬t) ∧ ¬(p ∧ l) := by
  simp [test,«rav-zera»,«rav-chisda»] at * <;> grind

theorem boundary (h t p l : Prop) (q : test «rav-zera» «rav-chisda» h t p l) :
    (test «rav-zera» «rav-chisda» h (¬t) p (¬l) ↔ h) := by
  simp [test,«rav-zera»,«rav-chisda»] at * <;> grind

end Talmud.SpiceCuttingClassification
