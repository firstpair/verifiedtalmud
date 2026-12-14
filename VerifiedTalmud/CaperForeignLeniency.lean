import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 36a:22-24. Mar bar Rav Ashi’s caper practice is explained through Rabbi Akiva while a more lenient path is proposed.
MODEL: Compare allowing buds but not berries with extending the foreign doubt rule to both. Track what may be eaten, without resolving the dispute.
-/
namespace Talmud.CaperForeignLeniency
open Catalog

def test (v w : Person) (b t d : Prop) := v=«mar-b-rav-ashi» ∧ w=«rabbi-akiva» ∧ ((b ∨ (t ∧ d)))

theorem criterion (t d : Prop) :
    test «mar-b-rav-ashi» «rabbi-akiva» False t d ∧ test «mar-b-rav-ashi» «rabbi-akiva» True t d ↔ t ∧ d := by
  simp [test,«mar-b-rav-ashi»,«rabbi-akiva»] at * <;> grind

theorem boundary (b t : Prop) :
    test «mar-b-rav-ashi» «rabbi-akiva» b t True ∧ ¬test «mar-b-rav-ashi» «rabbi-akiva» b t False ↔ t ∧ ¬b := by
  simp [test,«mar-b-rav-ashi»,«rabbi-akiva»] at * <;> grind

end Talmud.CaperForeignLeniency
