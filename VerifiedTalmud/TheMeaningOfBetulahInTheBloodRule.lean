import VerifiedTalmud.Catalog
/-! 8b:9. Assume the cause is established. The baraita retains the category in the absence of prior menstrual flow, independently of bleeding from marriage or birth. Model only the technical category used here. The distinction turns on whether menstrual flow has ever occurred. -/
namespace Talmud.TheMeaningOfBetulahInTheBloodRule
open Catalog

def words : List String := ["איזו", "היא", "בתולה", "כל", "שלא", "ראתה", "כו'", "ת\"ר", "נשאת", "וראתה", "דם", "מחמת", "נישואין", "ילדה", "וראתה", "דם", "מחמת", "לידה", "עדיין", "אני", "קורא", "לה", "בתולה", "שהרי", "בתולה", "שאמרו", "בתולת", "דמים", "ולא", "בתולת", "בתולים"]

abbrev status1582 (menstrual _marriage _birth : Bool) := !menstrual

theorem textualCase (m b : Bool) :
    ((words.drop 8).take 15 = ["נשאת", "וראתה", "דם", "מחמת", "נישואין", "ילדה", "וראתה", "דם", "מחמת", "לידה", "עדיין", "אני", "קורא", "לה", "בתולה"]) ∧
    (status1582 false m b = status1582 false false false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (t b : Bool) :
    ((words.drop 23).take 8 = ["שהרי", "בתולה", "שאמרו", "בתולת", "דמים", "ולא", "בתולת", "בתולים"]) ∧
    (status1582 t false b = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.TheMeaningOfBetulahInTheBloodRule
