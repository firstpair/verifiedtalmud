import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 147a:6. Rav Ḥisda permits the shoulder scarf even without the thread observed in the incident.
MODEL: Compare the actual ruling with a proposed thread requirement, keeping all other scarf conditions explicit.
-/
namespace Talmud.ScarfThreadEvidence
open Catalog

def test (v : Person) (o t n : Prop) := v=«rav-chisda» ∧ (o ∧ (n → t))

theorem criterion (o t : Prop) :
    test «rav-chisda» o t False ∧ ¬test «rav-chisda» o t True ↔ o ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (o : Prop) :
    (test «rav-chisda» o True False ↔ test «rav-chisda» o True True) ∧ ((test «rav-chisda» o False False ↔ test «rav-chisda» o False True) ↔ ¬o) := by
  simp [test] at * <;> grind

end Talmud.ScarfThreadEvidence
