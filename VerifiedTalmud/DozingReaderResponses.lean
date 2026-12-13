import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 18b:9. Rav Ashi describes a dozing reader by a response to a call, inability to reason out an answer and recall after prompting.
MODEL: Classify only the reported state. Exclusion from it is not itself a decision about a fully alert reader’s fulfillment.
-/
namespace Talmud.DozingReaderResponses
open Catalog

def test (v : Person) (a r p : Prop) := v=«rav-ashi» ∧ (a ∧ ¬r ∧ p)

theorem criterion (a r p : Prop) :
    test «rav-ashi» a r True ∧ ¬test «rav-ashi» a r p ↔ a ∧ ¬r ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (a r p : Prop) (q : ¬test «rav-ashi» a r p) :
    test «rav-ashi» a False p ↔ a ∧ r ∧ p := by
  simp [test] at * <;> grind

end Talmud.DozingReaderResponses
