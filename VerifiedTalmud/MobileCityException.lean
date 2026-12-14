import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 150a:6-7. Rav Ashi distinguishes self-moving assets in a city sale.
MODEL: Study inclusion under a general land classification or a comprehensive sale. Model self-movement as defeating ordinary inclusion under either classification.
-/
namespace Talmud.MobileCityException
open Catalog

def test (v : Person) (l m c : Prop) := v=«rav-ashi» ∧ (c ∨ l ∧ ¬m)

theorem criterion (m c : Prop) :
    (test «rav-ashi» True m c ↔ test «rav-ashi» False m c) ↔ m ∨ c := by
  simp [test] at * <;> grind

theorem boundary (l m : Prop) :
    test «rav-ashi» l m True ∧ ¬test «rav-ashi» l m False ↔ ¬l ∨ m := by
  simp [test] at * <;> grind

end Talmud.MobileCityException
