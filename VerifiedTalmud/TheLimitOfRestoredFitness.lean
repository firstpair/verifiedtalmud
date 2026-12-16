import VerifiedTalmud.Catalog
/-! 76a:6. Track the baraita’s contrast between the original defect and its closure in the case it describes. The second case concerns an animal’s lung. Covering by the specified membrane fails to restore its former status. The contrast matters precisely when covering is present. -/
namespace Talmud.TheLimitOfRestoredFitness
open Catalog

def words : List String := ["ת\"ר", "ניקב", "פסול", "מפני", "שהוא", "שותת", "נסתם", "כשר", "מפני", "שהוא", "מוליד", "וזהו", "פסול", "שחוזר", "להכשירו", "זהו", "למעוטי", "מאי", "למעוטי", "קרום", "שעלה", "מחמת", "מכה", "בריאה", "דאינו", "קרום"]

abbrev restored319 (firstCase closed : Bool) := firstCase && closed

theorem textualCase (c : Bool) :
    ((words.drop 1).take 2 = ["ניקב", "פסול"] ∧
     (words.drop 6).take 2 = ["נסתם", "כשר"] ∧
     (words.drop 11).take 4 = ["וזהו", "פסול", "שחוזר", "להכשירו"]) ∧
    (restored319 true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 15).take 3 = ["זהו", "למעוטי", "מאי"] ∧
     (words.drop 19).take 7 = ["קרום", "שעלה", "מחמת", "מכה", "בריאה", "דאינו", "קרום"]) ∧
    (restored319 true c ≠ restored319 false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheLimitOfRestoredFitness
