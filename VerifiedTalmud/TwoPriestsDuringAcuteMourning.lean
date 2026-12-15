import VerifiedTalmud.Catalog
/-! 12b:14. The coordinates denote rending below, offering and eating in acute mourning. False for the first coordinate means rending from above. Only the High Priest offers during acute mourning, while neither eats. -/
namespace Talmud.TwoPriestsDuringAcuteMourning
open Catalog

def words : List String := ["מתני׳", "כהן", "גדול", "פורם", "מלמטה", "וההדיוט", "מלמעלה", "כהן", "גדול", "מקריב", "אונן", "ולא", "אוכל", "וההדיוט", "לא", "מקריב", "ולא", "אוכל:"]

abbrev mourning58 (high : Bool) := (high,high,false)

theorem textualCase (h : Bool) :
    ((words.drop 1).take 6 = ["כהן", "גדול", "פורם", "מלמטה", "וההדיוט", "מלמעלה"]) ∧
    ((mourning58 h).1 = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 7).take 11 = ["כהן", "גדול", "מקריב", "אונן", "ולא", "אוכל", "וההדיוט", "לא", "מקריב", "ולא", "אוכל:"]) ∧
    ((mourning58 h).2.1 = h ∧ (mourning58 h).2.2 = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoPriestsDuringAcuteMourning
