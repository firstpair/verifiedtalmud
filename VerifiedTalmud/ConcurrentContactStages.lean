import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 37b:8-10. The report in Rav Nahman’s name distinguishes concurrent contact from later contact and describes an intervening extension.
MODEL: Model seven-day status rather than evening status for this secondary contact. Let a and b track the original and intervening outcomes and r the restored scriptural rule.
-/
namespace Talmud.ConcurrentContactStages
open Catalog

def test (v : Person) (c a b r : Prop) := v=«rav-nachman-b-yaakov» ∧ ((a ↔ c) ∧ b ∧ (r ↔ c))

theorem criterion (c a b r : Prop) (h : test «rav-nachman-b-yaakov» c a b r) :
    a ↔ r := by
  simp [test] at * <;> grind

theorem boundary (c a b r : Prop) (h : test «rav-nachman-b-yaakov» c a b r) :
    (¬a ∧ b ∧ ¬r) ↔ ¬c := by
  simp [test] at * <;> grind

end Talmud.ConcurrentContactStages
