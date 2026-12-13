import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 5b:10-12. The discussion qualifies Rav’s hidden weeping and Rav Pappa’s denial of sadness by place and occasion.
MODEL: Model compatibility with a report of weeping, not inevitability. The destruction exception allows an outer report even under the ordinary restriction.
-/
namespace Talmud.InnerChambersException
open Catalog

def test (v w : Person) (i d c : Prop) := v=«rav» ∧ w=«rav-pappa» ∧ (c → i ∨ d)

theorem criterion (i d : Prop) :
    test «rav» «rav-pappa» i d True ∧ ¬test «rav» «rav-pappa» i False True ↔ ¬i ∧ d := by
  simp [test,«rav»,«rav-pappa»] at * <;> grind

theorem boundary (i c : Prop) :
    (test «rav» «rav-pappa» i True c ↔ test «rav» «rav-pappa» i False c) ↔ i ∨ ¬c := by
  simp [test,«rav»,«rav-pappa»] at * <;> grind

end Talmud.InnerChambersException
