import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 30a:3-5. Rav Huna reads the servant as a euphemism for the speaker. The alternative literal reading introduces a family qualification.
MODEL: Represent only the objection from ordinary permission. Compare the fully present and absent family cases without deciding the variant tannaitic attribution.
-/
namespace Talmud.LiteralServant
open Catalog

def test (v : Person) (euphemism family : Prop) := v=«rav-huna» ∧ ¬euphemism ∧ family

theorem sensitivity (e : Prop) :
    (test «rav-huna» e True ↔ test «rav-huna» e False) ↔ e := by
  simp [test] at * <;> grind

theorem ambiguity (f : Prop) :
    ¬test «rav-huna» True f ∧ ¬test «rav-huna» False f ↔ ¬f := by
  simp [test] at * <;> grind

end Talmud.LiteralServant
