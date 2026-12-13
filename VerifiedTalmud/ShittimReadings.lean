import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 106a:12. Eliezer reads Shittim as a place name and Joshua hears an allusion to conduct.
MODEL: Treat geographical and homiletic support as independent. Test an added exclusivity hypothesis rather than assuming the readings conflict.
-/
namespace Talmud.ShittimReadings
open Catalog

def test (v : Person) (exclusive place conduct : Prop) := (exclusive → ¬(place ∧ conduct)) ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ place ∨ v=«rabbi-yehoshua-b-hananyah» ∧ conduct)

theorem criterion (p c : Prop) :
    test «rabbi-eliezer-b-hyrcanus» False p c ∧ test «rabbi-yehoshua-b-hananyah» False p c ↔ p ∧ c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (p c : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» True p c ∨ test «rabbi-yehoshua-b-hananyah» True p c) ↔ ¬(p ↔ c) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.ShittimReadings
