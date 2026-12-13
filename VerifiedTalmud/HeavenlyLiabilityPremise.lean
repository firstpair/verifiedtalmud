import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 82b:12-13. Rav Sheshet’s proposed negative answer relies on incompatibility between a reported human response and heavenly liability.
MODEL: Test the exclusion premise explicitly. Do not turn the provisional inference into a final ruling.
-/
namespace Talmud.HeavenlyLiabilityPremise
open Catalog

def test (v : Person) (human heavenly exclusive : Prop) := v=«rav-sheshet» ∧ human ∧ (exclusive → ¬(human ∧ heavenly))

theorem criterion (h c e : Prop) :
    test «rav-sheshet» h c e ∧ c ↔ h ∧ c ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) :
    (∀ h c : Prop, test «rav-sheshet» h c e → ¬c) ↔ e := by
  constructor
  · intro h
    by_cases k : e
    · exact k
    · exact False.elim (h True True (by simp [test,k]) trivial)
  · intro h a b k
    simp [test,h] at k <;> grind

end Talmud.HeavenlyLiabilityPremise
