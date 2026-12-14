import VerifiedTalmud.Catalog
/-! 42a:3. The flags mark that the spine is broken and that its cord is severed. Both are required. The flags mark a perforation and that it reaches the chamber. A perforation short of the chamber does not. -/
namespace Talmud.SpineAndHeartAsTereifot
open Catalog

def words : List String := ["מתני׳", "אלו", "טרפות", "בבהמה", "נקובת", "הוושט", "ופסוקת", "הגרגרת", "ניקב", "קרום", "של", "מוח", "ניקב", "הלב", "לבית", "חללו", "נשברה", "השדרה", "ונפסק", "החוט", "שלה", "ניטל", "הכבד", "ולא", "נשתייר", "הימנו", "כלום"]

abbrev spineTereifa (broken cordSevered : Bool) : Bool := broken && cordSevered
abbrev heartTereifa (perforated toChamber : Bool) : Bool := perforated && toChamber

theorem textualCase (c : Bool) :
    ((words.drop 16).take 5 = ["נשברה", "השדרה", "ונפסק", "החוט", "שלה"]) ∧
    (spineTereifa true true = true ∧ spineTereifa true false = false ∧ spineTereifa false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p c : Bool) :
    ((words.drop 12).take 4 = ["ניקב", "הלב", "לבית", "חללו"]) ∧
    (heartTereifa true false = false ∧ heartTereifa true true = true ∧ (heartTereifa p c = true → c = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.SpineAndHeartAsTereifot
