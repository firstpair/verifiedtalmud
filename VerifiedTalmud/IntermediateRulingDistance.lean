import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 138a:7. Abaye has Rabbi Eliezer respond to the intermediate exemption rather than Rabbi Meir’s liability.
MODEL: Each ruling specifies initial permission and liability. Measure changes of each feature separately, allowing only consistent combinations. Let p and l be the proposed intermediate status. Require a single change from each endpoint.
-/
namespace Talmud.IntermediateRulingDistance
open Catalog

def test (v w : Person) (p l : Prop) := v=«abaye» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (¬(p ∧ l) ∧ (p ↔ l))

theorem criterion (p l : Prop) (q : test «abaye» «rabbi-eliezer-b-hyrcanus» p l) :
    ¬p ∧ ¬l := by
  simp [test,«abaye»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (p l : Prop) (q : ¬(p ∧ l)) :
    ¬test «abaye» «rabbi-eliezer-b-hyrcanus» p l ↔ (p ∨ l) := by
  simp [test,«abaye»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.IntermediateRulingDistance
