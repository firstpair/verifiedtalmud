import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 54a:6-7. Rava allows the possibility of voluntary worship. Rav Ashi argues for certainty.
MODEL: Use possible and certain as separate flags with certainty entailing possibility. Only compare explanatory strength.
-/
namespace Talmud.VoluntaryAlternative
open Catalog

def test (v : Person) (possible certain : Prop) := possible ∧ (v=«rava» ∨ certain)

theorem separate (p c : Prop) :
    (test «rava» p c ∧ ¬test «rav-ashi» p c) ↔ p ∧ ¬c := by
  simp [test,«rava»,«rav-ashi»] at * <;> grind

theorem transfer (p c : Prop) (h : test «rav-ashi» p c) :
    test «rava» p c ∧ ¬test «rava» (¬p) c := by
  simp [test,«rava»,«rav-ashi»] at * <;> grind

end Talmud.VoluntaryAlternative
