import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 52a:23-25. The Gemara asks why the verbal analogy is needed alongside Rav Naḥman’s ethical principle. The answer distinguishes qualification from preference.
MODEL: Model two rival readings of eligibility for the preferred alternative. Preference operates only among eligible options.
-/
namespace Talmud.AnalogyAndPreference
open Catalog

def test (v : Person) (analogy independent preference : Prop) := v=«rav-nachman-b-yaakov» ∧ (analogy ∨ independent) ∧ preference

theorem criterion (i p : Prop) :
    test «rav-nachman-b-yaakov» True i p ∧ ¬test «rav-nachman-b-yaakov» False i p ↔ p ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (a i : Prop) :
    (test «rav-nachman-b-yaakov» a i True ↔ test «rav-nachman-b-yaakov» a i False) ↔ ¬a ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.AnalogyAndPreference
