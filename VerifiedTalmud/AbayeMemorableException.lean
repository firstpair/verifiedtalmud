import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 75b:10. Two reports of Abaye invoke one unusual feature or two as memorable exceptions.
MODEL: In this ben pekua discussion use f for the distinctive offspring feature, m for the corresponding maternal feature. Flag d selects the narrower report. Model coverage of the express exception, not a contrary ruling outside it.
-/
namespace Talmud.AbayeMemorableException
open Catalog

def test (v : Person) (d f m : Prop) := v=«abaye» ∧ (f ∧ (d → m))

theorem criterion (f m : Prop) :
    test «abaye» False f m ∧ ¬test «abaye» True f m ↔ f ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (d f m : Prop) :
    (test «abaye» d f m ↔ test «abaye» d m f) ↔ d ∨ (f ↔ m) := by
  simp [test] at * <;> grind

end Talmud.AbayeMemorableException
