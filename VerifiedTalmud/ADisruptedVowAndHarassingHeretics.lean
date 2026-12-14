import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23a:4–5. The first flag marks his answer that he would still have vowed with this in mind, the second an opening found for him. A vow is dissolved only when he would not have vowed. The first flag marks a new situation, the second one that is common. Heretics who harass the Sages are common, so the beating is not a new situation. -/
namespace Talmud.ADisruptedVowAndHarassingHeretics
open Catalog

def paragraph4 : List String := ["רבי", "ישמעאל", "בר", "רבי", "יוסי", "הוה", "ליה", "נדרא", "למישרא", "אתא", "לקמייהו", "דרבנן", "אמרו", "ליה", "נדרת", "אדעתא", "דהכי", "אמר", "להו", "אין", "נדרתא", "אדעתא", "דהכי", "אמר", "להו", "אין", "כמה", "זימנין", "כיוון", "דחזא", "ההוא", "קצרא", "דמצטערי", "רבנן", "מחייה", "באוכלא", "דקצרי", "אמר", "אדעתא", "דמחי", "לי", "קצרא", "לא", "נדרי", "ושריה", "לנפשיה"]
def paragraph5 : List String := ["אמר", "ליה", "רב", "אחא", "מדיפתי", "לרבינא", "האי", "נולד", "הוא", "דלא", "מסיק", "אדעתיה", "דמחי", "ליה", "קצרא", "ותנינא", "אין", "פותחין", "לו", "בנולד", "אמר", "ליה", "האי", "לאו", "נולד", "הוא", "דשכיחי", "אפיקורי", "דמצערי", "רבנן"]

def words : List String := paragraph4 ++ paragraph5
abbrev dissolved (wouldStillVow opened : Bool) : Bool := opened && !wouldStillVow
abbrev validOpening (newSituation common : Bool) : Bool := !newSituation || common

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 1).take 4 = ["ישמעאל", "בר", "רבי", "יוסי"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 48).take 3 = ["רב", "אחא", "מדיפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 51).take 1 = ["לרבינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 14).take 6 = ["נדרת", "אדעתא", "דהכי", "אמר", "להו", "אין"]) ∧
    (dissolved w true = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 68).take 8 = ["האי", "לאו", "נולד", "הוא", "דשכיחי", "אפיקורי", "דמצערי", "רבנן"]) ∧
    (validOpening true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ADisruptedVowAndHarassingHeretics
