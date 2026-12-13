import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 20b:9-11. Rav Zevid cites the departure rule and Rav Pappa explains it by the purpose of leaving.
MODEL: Compare the apparent duration reading with the proposed bodily-function reading. For each index whether immersion rather than hand and foot sanctification is the prescribed response. Do not infer a rule for unrelated departures.
-/
namespace Talmud.BriefDepartureReading
open Catalog

def test (v : Person) (l d : Prop) := v=«rav-zevid» ∧ l ∨ v=«rav-pappa» ∧ d

theorem criterion (l d : Prop) :
    (test «rav-zevid» l d ↔ test «rav-pappa» l d) ↔ ((l → d) ∧ (¬l → ¬d)) := by
  simp [test,«rav-zevid»,«rav-pappa»] at * <;> grind

theorem boundary (l d f : Prop) (h : test «rav-pappa» l d) (q : ¬test «rav-pappa» l f) :
    d ∧ ¬f ∧ ¬((test «rav-zevid» l d ↔ test «rav-pappa» l d) ∧ (test «rav-zevid» l f ↔ test «rav-pappa» l f)) := by
  simp [test,«rav-zevid»,«rav-pappa»] at * <;> grind

end Talmud.BriefDepartureReading
