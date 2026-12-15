import VerifiedTalmud.Catalog
/-! 31b:5–6. Colors are numbered (0 black, 1 white). A black bull among white ones, or a white among black, is inferior. Values are ranked, gold 2 and silver 1. Beit Shammai hold the silver coin consecrated when gold was named, which fits consecrating the lesser. -/
namespace Talmud.BlackAmongWhiteBulls
open Catalog

def paragraph5 : List String := ["אמר", "רב", "חסדא", "אוכמא", "בחיורא", "לקיא", "חיורא", "באוכמא", "לקיא", "תנן", "שחור", "שיצא", "מביתי", "ראשון", "הקדש", "קס\"ד", "כי", "מקדיש", "בעין", "רעה", "מקדיש", "ואמרי", "ב\"ש", "הוי", "הקדש"]
def paragraph6 : List String := ["ואלא", "מאי", "בעין", "יפה", "מקדיש", "דינר", "של", "זהב", "שיעלה", "בידי", "ראשון", "ועלה", "כסף", "בש\"א", "הקדש"]

def words : List String := paragraph5 ++ paragraph6
abbrev inferior (color herdColor : Nat) : Bool := color != herdColor
abbrev lesserConsecrated (said came : Nat) : Bool := came < said

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 6 = ["אוכמא", "בחיורא", "לקיא", "חיורא", "באוכמא", "לקיא"]) ∧
    (inferior 0 1 = true ∧ inferior 1 0 = true ∧ inferior 0 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 30).take 8 = ["דינר", "של", "זהב", "שיעלה", "בידי", "ראשון", "ועלה", "כסף"]) ∧
    (lesserConsecrated 2 1 = true ∧ lesserConsecrated 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlackAmongWhiteBulls
