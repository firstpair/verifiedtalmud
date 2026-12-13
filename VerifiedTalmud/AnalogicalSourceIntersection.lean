import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 79a:5-7. Rabbi Eliezer matches intention defects and Rabbi Yehoshua matches absence of excision, proposing wrong designation as an additional comparison.
MODEL: Let i indicate an intention defect and k excision exposure. Test fitness as a comparator under each stated criterion alone without inferring assent from silence.
-/
namespace Talmud.AnalogicalSourceIntersection
open Catalog

def test (v : Person) (i k : Prop) := (v=«rabbi-eliezer-b-hyrcanus» ∧ i) ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ ¬k)

theorem criterion (i k : Prop) :
    test «rabbi-eliezer-b-hyrcanus» i k ∧ test «rabbi-yehoshua-b-hananyah» i k ↔ i ∧ ¬k := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (i k : Prop) :
    ¬(test «rabbi-eliezer-b-hyrcanus» i k ↔ test «rabbi-yehoshua-b-hananyah» i k) ↔ (i ↔ k) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.AnalogicalSourceIntersection
