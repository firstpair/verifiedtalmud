import VerifiedTalmud.Catalog
/-! 25b:15. The aligned explanation at 25b:16 assigns seven ritual days to the male companion alone. Applying the stricter count changes the result to fourteen. If the companion is female the ordinary count already reaches fourteen days. Only this ritual interval is compared. -/
namespace Talmud.SandalCompanionDifference
open Catalog

def words : List String := ["למה", "הזכירו", "סנדל", "והלא", "אין", "סנדל", "שאין", "עמו", "ולד"]

def context25bp16 : List String := ["אי", "דאתילידא", "נקבה", "בהדיה", "ה\"נ", "הכא", "במאי", "עסקינן", "דאתיליד", "זכר", "בהדיה"]
def daysAlone (femaleCompanion : Bool) : Nat := if femaleCompanion then 14 else 7
def stricterDays (female : Bool) := max (daysAlone female) 14

theorem textualCase  :
    ((words.drop 0).take 3 = ["למה", "הזכירו", "סנדל"]) ∧
    ((context25bp16.drop 0).take 11 = ["אי", "דאתילידא", "נקבה", "בהדיה", "ה\"נ", "הכא", "במאי", "עסקינן", "דאתיליד", "זכר", "בהדיה"] ∧ (daysAlone false = 7 ∧ stricterDays false = 14)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (female : Bool) :
    ((words.drop 3).take 6 = ["והלא", "אין", "סנדל", "שאין", "עמו", "ולד"]) ∧
    ((context25bp16.drop 0).take 11 = ["אי", "דאתילידא", "נקבה", "בהדיה", "ה\"נ", "הכא", "במאי", "עסקינן", "דאתיליד", "זכר", "בהדיה"] ∧ (stricterDays female = daysAlone female ↔ female = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases female <;> decide

end Talmud.SandalCompanionDifference
