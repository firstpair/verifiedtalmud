import VerifiedTalmud.Catalog
/-! 23a:5. The first flag marks Rav Ashi’s reading, the second fumigation rather than tying knots. Ameimar forbids both knots and fumigation, since fumigating produces a new scent. The flags are as before. Rav Ashi, in the name of a great man, explains it as fumigation and permits it, like meat placed on coals. -/
namespace Talmud.KeturaOnTheFestival
open Catalog

def words : List String := ["איכא", "דאמרי", "א\"ל", "אמימר", "מאי", "קטורא", "אי", "קטורא", "בידי", "מעשה", "אומן", "הוא", "אי", "לעשן", "אסור", "דקא", "מוליד", "ריחא", "אמר", "רב", "אשי", "אנא", "אמריתה", "נהליה", "ומשמיה", "דגברא", "רבה", "אמריתה", "נהליה", "לעולם", "לעשן", "ומידי", "דהוה", "אבשרא", "אגומרי:"]

abbrev allowed (ashiView fumigation : Bool) : Bool := ashiView && fumigation

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 3).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 18).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 6 = ["אי", "לעשן", "אסור", "דקא", "מוליד", "ריחא"]) ∧
    (allowed false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["לעולם", "לעשן", "ומידי", "דהוה"]) ∧
    (allowed true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.KeturaOnTheFestival
