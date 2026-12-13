import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107b:7. Rav Ashi limits the dispute of Eliezer and Yehoshua to trapping a species not ordinarily caught.
MODEL: Hold the other grounds for liability fixed. The other act mentioned in the exchange has a common outcome.
-/
namespace Talmud.CaptureDisputeScope
open Catalog

def test (v : Person) (trapping usual : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ (¬trapping ∨ usual)

theorem criterion (t u : Prop) :
    test «rabbi-eliezer-b-hyrcanus» t u ∧ ¬test «rabbi-yehoshua-b-hananyah» t u ↔ t ∧ ¬u := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (t : Prop) :
    (∀ u : Prop, test «rabbi-eliezer-b-hyrcanus» t u ↔ test «rabbi-yehoshua-b-hananyah» t u) ↔ ¬t := by
  constructor
  · intro h
    simpa [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] using h False
  · intro h u
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,h]

end Talmud.CaptureDisputeScope
