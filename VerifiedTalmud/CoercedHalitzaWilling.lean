import VerifiedTalmud.Catalog
/-! 106a:13–14. The flag says whether he says I want. Until willing. -/
namespace Talmud.CoercedHalitzaWilling
open Catalog

def paragraph13 : List String := ["הכי", "קאמר", "חליצה", "מוטעת", "לעולם", "כשר", "וגט", "מוטעה", "לעולם", "פסול", "חליצה", "מעושית", "וגט", "מעושה", "זימנין", "כשר", "וזימנין", "פסול", "הא", "דאמר", "רוצה", "אני", "הא", "דלא", "אמר", "רוצה", "אני"]
def paragraph14 : List String := ["דתניא", "(ויקרא", "כב,", "יח)", "יקריב", "אותו", "מלמד", "שכופין", "אותו", "יכול", "בעל", "כרחו", "ת\"ל", "לרצונו", "הא", "כיצד", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני", "וכן", "אתה", "מוצא", "בגיטי", "נשים", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]

def words : List String := paragraph13 ++ paragraph14
abbrev valid5121 (saysWilling : Bool) : Bool := saysWilling

theorem textualCase  :
    ((words.drop 18).take 9 = ["הא", "דאמר", "רוצה", "אני", "הא", "דלא", "אמר", "רוצה", "אני"]) ∧
    (valid5121 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 6 = ["כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]) ∧
    (valid5121 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoercedHalitzaWilling
