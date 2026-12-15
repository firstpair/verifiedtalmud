import VerifiedTalmud.Catalog
/-! 70a:4–5. The flag says he would be seized as a thief if caught. Then he feared to touch the wine and it is permitted; otherwise it is forbidden. First flag: he has an excuse for being there; second: touching would be done openly. With an excuse he may have touched it and it is forbidden; without one he would not dare. -/
namespace Talmud.GentileAmongTheBarrels
open Catalog

def paragraph4 : List String := ["ההוא", "אושפיזא", "דהוה", "יתיב", "ביה", "חמרא", "דישראל", "אישתכח", "עובד", "כוכבים", "דהוה", "יתיב", "בי", "דני", "אמר", "רבא", "אם", "נתפס", "עליו", "כגנב", "שרי", "ואי", "לא", "אסיר"]
def paragraph5 : List String := ["ההוא", "ביתא", "דהוה", "יתיב", "ביה", "חמרא", "אישתכח", "עובד", "כוכבים", "דהוה", "קאים", "בי", "דני", "אמר", "רבא", "אי", "אית", "ליה", "לאישתמוטי", "חמרא", "אסיר", "ואי", "לא", "חמרא", "שרי", "מיתיבי", "ננעל", "הפונדק", "או", "שאמר", "לו", "שמור", "אסור", "מאי", "לאו", "אע\"ג", "דלית", "ליה", "לאישתמוטי", "לא", "בדאית", "ליה", "לאישתמוטי"]

def words : List String := paragraph4 ++ paragraph5
abbrev wineAtInn (caughtAsThief : Bool) : Bool := caughtAsThief
abbrev wineInHouse (hasExcuse : Bool) (touchedOpenly : Bool) : Bool := !hasExcuse || !touchedOpenly

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["אם", "נתפס", "עליו", "כגנב", "שרי", "ואי", "לא", "אסיר"]) ∧
    (wineAtInn true = true ∧ wineAtInn false = false ∧ wineInHouse false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 39).take 10 = ["אי", "אית", "ליה", "לאישתמוטי", "חמרא", "אסיר", "ואי", "לא", "חמרא", "שרי"]) ∧
    (wineInHouse true true = false ∧ wineInHouse false true = true ∧ wineAtInn c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GentileAmongTheBarrels
