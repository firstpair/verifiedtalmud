import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 138b:10-12. Rava requires recognition at the original proceeding so that a later court can record it without fresh recognition.
MODEL: Model verification by a first court or review of witnesses. Require a reliable original identity check where the successor relies on a judicial act.
-/
namespace Talmud.JudicialRecognitionChain
open Catalog

def test (v : Person) (c f r : Prop) := v=«rava» ∧ (((c → f) ∧ (¬c → r)))

theorem criterion (f r : Prop) :
    test «rava» True f r ∧ ¬test «rava» False f r ↔ f ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (f r : Prop) :
    test «rava» True f r ∧ test «rava» False f r ↔ f ∧ r := by
  simp [test] at * <;> grind

end Talmud.JudicialRecognitionChain
