import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:3:6. Rabbi Yose son of Ḥalafta explains David’s two treatments by material and the Sages by annulment.
MODEL: Use metal or wood only and compare predictions for carrying away under the two accounts.
-/
namespace Talmud.CarriedImagesDistinction
open Catalog

def test (v : Person) (m a : Prop) := v=«rabbi-yose-b-chalafta» ∧ m ∨ v=«king-david» ∧ a

theorem criterion (m a : Prop) :
    (test «rabbi-yose-b-chalafta» m a ↔ test «king-david» m a) ↔ (m ↔ a) := by
  simp [test,«rabbi-yose-b-chalafta»,«king-david»] at * <;> grind

theorem boundary (m a : Prop) (h : test «rabbi-yose-b-chalafta» m a ∧ ¬test «king-david» m a) :
    test «king-david» (¬m) (¬a) ∧ ¬test «rabbi-yose-b-chalafta» (¬m) (¬a) := by
  simp [test,«rabbi-yose-b-chalafta»,«king-david»] at * <;> grind

end Talmud.CarriedImagesDistinction
