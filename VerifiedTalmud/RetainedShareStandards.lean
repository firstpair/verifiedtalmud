import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 78b:7-9. Rav and Rabbi Yehuda HaNasi use different features of the retained part to exclude enhanced payment.
MODEL: Compare Rav’s condition of becoming permitted through slaughter and Rabbi’s condition of being indispensable to it. Treat the classifications independently without assigning disputed examples.
-/
namespace Talmud.RetainedShareStandards
open Catalog

def test (v : Person) (p i : Prop) := v=«rav» ∧ p ∨ v=«rabi» ∧ i

theorem criterion (p i : Prop) :
    ¬(test «rav» p i ↔ test «rabi» p i) ↔ (p ∨ i) ∧ ¬(p ∧ i) := by
  simp [test,«rav»,«rabi»] at * <;> grind

theorem boundary (p i : Prop) (h : i → p) :
    (test «rabi» p i → test «rav» p i) ∧ (¬(test «rav» p i ↔ test «rabi» p i) → p ∧ ¬i) := by
  simp [test,«rav»,«rabi»] at * <;> grind

end Talmud.RetainedShareStandards
