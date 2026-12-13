import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 41b:1-3. Rabbi Yoḥanan’s side resists a one-way inference by pointing to the unpaid bailee’s possible double payment.
MODEL: Compare the strength of the two category-specific liabilities, not actual payment on a single incident.
-/
namespace Talmud.BaileeComparisonBasis
open Catalog

def test (v : Person) (theft doubleRisk : Prop) := v=«rabbi-yochanan-b-napacha» ∧ theft ∧ ¬doubleRisk

theorem objection (t d : Prop) :
    (t ∧ ¬test «rabbi-yochanan-b-napacha» t d) ↔ t ∧ d := by
  simp [test] at * <;> grind

theorem distinct (t d : Prop) (h : t) :
    (test «rabbi-yochanan-b-napacha» t False ∧ ¬test «rabbi-yochanan-b-napacha» t d) ↔ d := by
  simp [test] at * <;> grind

end Talmud.BaileeComparisonBasis
