import VerifiedTalmud.Catalog
/-! 16b:13. She did not hear the word of excommunication from the scholar, so Rav Naḥman tells her to observe an admonition for one day. The flag says she heard the word of excommunication; only without it is the one-day admonition the rule. -/
namespace Talmud.RudeWomanAndTheDayOfAdmonition
open Catalog

def words : List String := ["ההיא", "איתתא", "דהוות", "יתבה", "בשבילא", "הוות", "פשטה", "כרעה", "וקא", "מניפה", "חושלאי", "והוה", "חליף", "ואזיל", "צורבא", "מרבנן", "ולא", "איכנעה", "מקמיה", "אמר", "כמה", "חציפא", "ההיא", "איתתא", "אתאי", "לקמיה", "דר\"נ", "אמר", "לה", "מי", "שמעת", "שמתא", "מפומיה", "אמרה", "ליה", "לא", "אמר", "לה", "זילי", "נהוגי", "נזיפותא", "חד", "יומא", "בנפשיך"]

abbrev daysOfAdmonition (p : Person) (heardBan : Bool) : Nat := if p = «rav-nachman-b-yaakov» then (if heardBan then 0 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 1 = ["דר\"נ"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 36).take 8 = ["אמר", "לה", "זילי", "נהוגי", "נזיפותא", "חד", "יומא", "בנפשיך"]) ∧
    (daysOfAdmonition «rav-nachman-b-yaakov» false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 29).take 4 = ["מי", "שמעת", "שמתא", "מפומיה"]) ∧
    (daysOfAdmonition «rav-nachman-b-yaakov» a = (if a then 0 else 1)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RudeWomanAndTheDayOfAdmonition
