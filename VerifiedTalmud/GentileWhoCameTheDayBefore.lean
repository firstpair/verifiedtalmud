import VerifiedTalmud.Catalog
/-! 66a:8–9. A gentile living in the courtyard: they forbid each other and cannot make an eruv. The flags mark an eruv and a renunciation; either permits carrying. Let them rent from him the day before. The flags mark a gentile and his arrival before Shabbat. -/
namespace Talmud.GentileWhoCameTheDayBefore
open Catalog

def paragraph8 : List String := ["אוסרין", "ואין", "מערבין", "אין", "מבטלין", "לאתויי", "מאי", "לאו", "לאתויי", "נכרי"]
def paragraph9 : List String := ["ואי", "דאתא", "מאתמול", "לוגר", "מאתמול"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustRent (gentile arrivedBefore : Bool) := gentile && arrivedBefore
abbrev mayCarry (eruv renounced : Bool) := eruv || renounced

theorem textualCase (e r : Bool) :
    ((words.drop 5).take 5 = ["לאתויי", "מאי", "לאו", "לאתויי", "נכרי"]) ∧
    (mayCarry e r = false ↔ e = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (g a : Bool) :
    ((words.drop 10).take 5 = ["ואי", "דאתא", "מאתמול", "לוגר", "מאתמול"]) ∧
    (mustRent g a = true ↔ g = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

end Talmud.GentileWhoCameTheDayBefore
