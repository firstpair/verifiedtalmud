import VerifiedTalmud.Catalog
/-! 32b:24. The passage encourages teaching children. It separately denies fulfillment by someone sounding the shofar as practice. The practice flag belongs to the source of the sound. Vary other conditions independently for player and listener. -/
namespace Talmud.PracticeAndTheListenerToPractice
open Catalog

def words : List String := ["אין", "מעכבין", "את", "התנוקות", "מלתקוע", "אבל", "מתעסקין", "עמהן", "עד", "שילמדו", "והמתעסק", "לא", "יצא", "והשומע", "מן", "המתעסק", "לא", "יצא:"]

abbrev meets109 (practice otherConditions : Bool) := !practice && otherConditions

theorem textualCase (p : Bool) :
    ((words.drop 6).take 4 = ["מתעסקין", "עמהן", "עד", "שילמדו"] ∧
     (words.drop 10).take 3 = ["והמתעסק", "לא", "יצא"]) ∧
    (meets109 p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 10).take 8 = ["והמתעסק", "לא", "יצא", "והשומע", "מן", "המתעסק", "לא", "יצא:"]) ∧
    (meets109 true a = false ∧ meets109 true b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PracticeAndTheListenerToPractice
