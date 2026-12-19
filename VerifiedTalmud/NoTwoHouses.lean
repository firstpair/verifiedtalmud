import VerifiedTalmud.Catalog
/-! 13a:5–6. Zealous. No. -/
namespace Talmud.NoTwoHouses
open Catalog

def paragraph5 : List String := ["ורבנן", "נימרו", "אינהו", "לנפשייהו", "אמרי", "לך", "רבנן", "כ\"ג", "זריז", "הוא", "אי", "זריז", "הוא", "למה", "מתקינין", "כהן", "אחר", "כיון", "דעבדינן", "ליה", "צרה", "כל", "שכן", "דמזדרז", "טפי"]
def paragraph6 : List String := ["ומי", "סגי", "ליה", "בתקנתא", "ביתו", "אמר", "רחמנא", "והך", "לאו", "ביתו", "היא", "דמקדש", "לה", "והא", "כמה", "דלא", "כניס", "לה", "לאו", "ביתו", "היא", "דכניס", "לה", "א\"כ", "הוה", "ליה", "שני", "בתים", "ורחמנא", "אמר", "(ויקרא", "טז,", "ו)", "וכפר", "בעדו", "ובעד", "ביתו", "ולא", "בעד", "שני", "בתים"]

def words : List String := paragraph5 ++ paragraph6
abbrev twoHouses4352 : Bool := false

theorem textualCase  :
    ((words.drop 7).take 3 = ["כ\"ג", "זריז", "הוא"]) ∧
    (twoHouses4352 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 62).take 4 = ["ולא", "בעד", "שני", "בתים"]) ∧
    (twoHouses4352 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoTwoHouses
