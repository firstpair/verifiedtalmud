import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 19a:14. Abaye questions a general attribution of majority rules and the response restricts the claim to the issue in dispute.
MODEL: Compare a domain-specific majority principle with a proposed universal rule covering an unrelated second domain. This is a logical scope comparison only.
-/
namespace Talmud.MajorityDomainRestriction
open Catalog

def test (v w : Person) (r d u : Prop) := v=«abaye» ∧ w=«rav-yosef-b-chiyya» ∧ (d ∧ (¬r → u))

theorem criterion (d u : Prop) :
    test «abaye» «rav-yosef-b-chiyya» True d u ∧ ¬test «abaye» «rav-yosef-b-chiyya» False d u ↔ d ∧ ¬u := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (r d u : Prop) (q : test «abaye» «rav-yosef-b-chiyya» r d u) :
    test «abaye» «rav-yosef-b-chiyya» r d (¬u) ↔ r := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.MajorityDomainRestriction
