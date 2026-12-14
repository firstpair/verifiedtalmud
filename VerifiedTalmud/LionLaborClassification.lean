import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 16b:4. A proposed answer relies on actual impairment under Rabbi Yehuda, while Rav Ashi evaluates ordinary fitness for work.
MODEL: Isolate only the labor-based objection to the sale, holding other restrictions fixed. Let impairment entail unfitness.
-/
namespace Talmud.LionLaborClassification
open Catalog

def test (v : Person) (i u : Prop) := (i → u) ∧ (v=«rabbi-yehudah-b-ilai» ∧ i ∨ v=«rav-ashi» ∧ u)

theorem criterion (i u : Prop) :
    test «rav-ashi» i u ∧ ¬test «rabbi-yehudah-b-ilai» i u ↔ u ∧ ¬i := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-ashi»] at * <;> grind

theorem boundary (i u : Prop) (q : test «rabbi-yehudah-b-ilai» i u) :
    test «rav-ashi» i u ∧ test «rav-ashi» False u ∧ ¬test «rabbi-yehudah-b-ilai» False u := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-ashi»] at * <;> grind

end Talmud.LionLaborClassification
