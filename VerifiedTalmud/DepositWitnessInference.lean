import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 37b:5-6. Rav Mordekhai objects that the alternative teaching removes the premise from which witnesses were inferred.
MODEL: The first report invokes a sanction requiring witnesses in the intentional case. The alternative states the offering in both cases. Test only implications, not absence of witnesses.
-/
namespace Talmud.DepositWitnessInference
open Catalog

def test (v : Person) (l i o : Prop) := v=«rav-mordekhai» ∧ ((l → i) ∧ (¬l → o))

theorem criterion (i o : Prop) :
    test «rav-mordekhai» True i o ∧ test «rav-mordekhai» False i o ↔ i ∧ o := by
  simp [test] at * <;> grind

theorem boundary (i o : Prop) (q : test «rav-mordekhai» False i o) :
    test «rav-mordekhai» False (¬i) o ∧ (test «rav-mordekhai» True i o ↔ i) := by
  simp [test] at * <;> grind

end Talmud.DepositWitnessInference
