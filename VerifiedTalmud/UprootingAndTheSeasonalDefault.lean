import VerifiedTalmud.Catalog
/-! 63a:15. Rav Hilkiya bar Tovi’s distinction at 63a:14 prompts this reply. Compare the guilt offering requiring explicit redesignation with the Paschal offering outside its season, holding other conditions fixed. Limit the test to change of designation. Compare availability of an explicit change with the change actually having taken effect. -/
namespace Talmud.UprootingAndTheSeasonalDefault
open Catalog

def words : List String := ["לשמו", "מיהא", "פטור", "אמאי", "נימא", "הואיל", "וראוין", "שלא", "לשמו", "בפנים", "הכי", "השתא", "התם", "בעי", "עקירה", "הכא", "פסח", "בשאר", "ימות", "השנה", "שלמים", "נינהו"]

def context63ap14 : List String := ["ואמר", "רב", "חלקיה", "בר", "טובי", "לא", "שנו", "אלא", "לשמו", "אבל", "שלא", "לשמו", "חייב"]
abbrev changed2101 (automatic explicitChange : Bool) := automatic || explicitChange
def inPassage (p : Person) : Bool :=
  if p = «hilqiah-b-tobi» then decide ((context63ap14.drop 1).take 4 = ["רב", "חלקיה", "בר", "טובי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 12).take 10 = ["התם", "בעי", "עקירה", "הכא", "פסח", "בשאר", "ימות", "השנה", "שלמים", "נינהו"]) ∧
    (changed2101 true e ≠ changed2101 false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a d : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 4).take 6 = ["נימא", "הואיל", "וראוין", "שלא", "לשמו", "בפנים"] ∧
     (words.drop 12).take 3 = ["התם", "בעי", "עקירה"]) ∧
    (((∃ e, changed2101 a e = true) ∧ changed2101 a d = false) ↔ a = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.UprootingAndTheSeasonalDefault
