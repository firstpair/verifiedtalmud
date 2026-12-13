import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 109a:10-11. Rav Sheshet and Rava each distinguish forgiveness to another from self-forgiveness under different tannaitic attributions.
MODEL: Let o denote another debtor and l a separate loan conversion. Test the forgiveness route f and the alternative loan explanation supplied by Rav Sheshet. No denial of loans by Rava is inferred.
-/
namespace Talmud.ForgivingOneSelf
open Catalog

def test (v : Person) (o l f : Prop) := (f ↔ o) ∧ ((v=«rav-sheshet» ∧ (f ∨ l)) ∨ (v=«rava» ∧ f))

theorem criterion (o l f : Prop) :
    test «rav-sheshet» o l f ∧ ¬test «rava» o l f ↔ ¬o ∧ l ∧ ¬f := by
  simp [test,«rav-sheshet»,«rava»] at * <;> grind

theorem boundary (o l f : Prop) :
    test «rava» o l f ↔ test «rav-sheshet» o False f := by
  simp [test,«rav-sheshet»,«rava»] at * <;> grind

end Talmud.ForgivingOneSelf
