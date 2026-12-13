import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 37a:13-18. Abaye aligns with Samuel’s reliance on Hillel and Rava with Rav’s adoption of Eleazar’s certainty restriction.
MODEL: Limit comparison to the lineage classes in this discussion. Treat the permissive reading as allowing the listed pairings and the restrictive one as requiring both statuses certain.
-/
namespace Talmud.DoubtfulPairPositions
open Catalog

def test (v : Person) (firstCertain secondCertain : Prop) := v=«abaye» ∨ v=«rava» ∧ firstCertain ∧ secondCertain

theorem criterion (a b : Prop) :
    test «abaye» a b ∧ ¬test «rava» a b ↔ ¬a ∨ ¬b := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rava» True b ∧ ¬test «rava» a b ↔ ¬a ∧ b := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.DoubtfulPairPositions
