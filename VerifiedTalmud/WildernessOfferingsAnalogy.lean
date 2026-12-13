import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 15b:16-17. Rav Yosef cites wilderness offerings, and Abaye questions transfer across two kinds of ostracism without fixing their relative severity.
MODEL: Suppose permission carries from a more serious case to a lighter one. Let h mean heavenly ostracism is the heavier, d and c permission under heavenly and court sanctions. Compare possible rankings, without attributing both to Abaye.
-/
namespace Talmud.WildernessOfferingsAnalogy
open Catalog

def test (v w : Person) (h d c : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«abaye» ∧ ((h ∧ d → c) ∧ (¬h ∧ c → d))

theorem criterion (h c : Prop) (q : test «rav-yosef-b-chiyya» «abaye» h True c) :
    (¬c → ¬h) ∧ (h → test «rav-yosef-b-chiyya» «abaye» (¬h) True c) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (d c : Prop) :
    test «rav-yosef-b-chiyya» «abaye» True d c ∧ test «rav-yosef-b-chiyya» «abaye» False d c ↔ (d ↔ c) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.WildernessOfferingsAnalogy
