import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 16a:13. Rava infers from the need for a release document that waiver of the balance alone is insufficient.
MODEL: Test the hypothetical substitution of oral waiver for formal release. Assume the text would not demand a redundant document.
-/
namespace Talmud.ReleaseDocument
open Catalog

def test (v : Person) (waiverSuffices documentNeeded : Prop) := v=«rava» ∧ (waiverSuffices → ¬documentNeeded)

theorem eliminate (w d : Prop) (h : test «rava» w d) (k : d) :
    ¬w ∧ ¬test «rava» True d := by
  simp [test] at * <;> grind

theorem asymmetry (w : Prop) :
    (test «rava» w True ∧ test «rava» w False) ↔ ¬w := by
  simp [test] at * <;> grind

end Talmud.ReleaseDocument
