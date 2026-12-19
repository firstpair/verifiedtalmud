import VerifiedTalmud.Catalog
/-! 60b:4. The initial suggestion gives weight to fear indoors. The model isolates that suggestion before introducing the danger outside. In the argument, the sword outside defeats the suggestion even when the rooms inspire fear. -/
namespace Talmud.FearWithinSwordOutside
open Catalog

def words : List String := ["וכי", "תימא", "ה\"מ", "[היכא]", "דליכא", "אימה", "מגואי", "אבל", "היכא", "דאיכא", "אימה", "מגואי", "כי", "נפיק", "יתיב", "ביני", "אינשי", "בצוותא", "בעלמא", "טפי", "מעלי", "ת\"ש", "מחוץ", "תשכל", "חרב", "ומחדרים", "אימה", "אע\"ג", "דמחדרים", "אימה", "מחוץ", "תשכל", "חרב"]

def suggestsLeaving (fearInside swordOutside : Bool) := fearInside && !swordOutside

theorem textualCase  :
    ((words.drop 7).take 5 = ["אבל", "היכא", "דאיכא", "אימה", "מגואי"] ∧
     (words.drop 15).take 6 = ["ביני", "אינשי", "בצוותא", "בעלמא", "טפי", "מעלי"]) ∧
    (suggestsLeaving true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (fear : Bool) :
    ((words.drop 27).take 6 = ["אע\"ג", "דמחדרים", "אימה", "מחוץ", "תשכל", "חרב"]) ∧
    (suggestsLeaving fear true = false) := by
  refine ⟨by decide, ?_⟩
  cases fear <;> decide

end Talmud.FearWithinSwordOutside
