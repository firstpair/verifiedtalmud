import VerifiedTalmud.Catalog
/-! 33b:17. The list ends with fringes after sukka, lulav and shofar. The order is significant for distinguishing two kinds of time restriction. Use the baraita’s daylight reading for fringes. In this comparison either seasonal or daily restriction supplies a time condition. -/
namespace Talmud.FourExamplesOfTimeBoundDuties
open Catalog

def words : List String := ["כל", "מצות", "עשה", "שהזמן", "גרמא", "וכו':", "ת\"ר", "איזוהי", "מצות", "עשה", "שהזמן", "גרמא", "סוכה", "ולולב", "שופר", "וציצית"]

abbrev examples155 := words.drop 12
abbrev time155 (seasonal daylight : Bool) := seasonal || daylight

theorem textualCase  :
    ((words.drop 7).take 5 = ["איזוהי", "מצות", "עשה", "שהזמן", "גרמא"] ∧
     (words.drop 12).take 4 = ["סוכה", "ולולב", "שופר", "וציצית"]) ∧
    (examples155.take 3 = ["סוכה","ולולב","שופר"] ∧ examples155.drop 3 = ["וציצית"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 14).take 2 = ["שופר", "וציצית"]) ∧
    (time155 false d = d ∧ time155 true false = time155 false true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FourExamplesOfTimeBoundDuties
