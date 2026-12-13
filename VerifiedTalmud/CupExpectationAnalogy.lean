import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 103a:9-10. Rava cites practice at the Exilarch’s house. The objection notes the cup here was present and intended.
MODEL: Test the proposed uncertainty rationale alone. Do not settle the separate appeal to Rav’s pupils.
-/
namespace Talmud.CupExpectationAnalogy
open Catalog

def test (v : Person) (available intended : Prop) := v=«rava» ∧ ¬(available ∧ intended)

theorem criterion (a i : Prop) :
    test «rava» a i ∧ ¬test «rava» True i ↔ ¬a ∧ i := by
  simp [test] at * <;> grind

theorem boundary (a i : Prop) :
    test «rava» a i ∧ test «rava» True i ∧ test «rava» a True ↔ ¬a ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.CupExpectationAnalogy
