import VerifiedTalmud.Catalog
/-! 54a:10–13. The flag says whether the subject is the impurity of piggul rather than its prohibition. As the rabbinic impurity of piggul and notar. -/
namespace Talmud.ImpurityOfPiggul
open Catalog

def paragraph10 : List String := ["מדרבנן"]
def paragraph11 : List String := ["אי", "הכי", "אימא", "סיפא", "וכן", "בפיגול", "וכן", "בנותר", "אי", "אמרת", "בשלמא", "דאורייתא", "היינו", "דאיכא", "פיגול", "ונותר", "אלא", "אי", "אמרת", "דרבנן", "פיגול", "ונותר", "בדרבנן", "מי", "איכא"]
def paragraph12 : List String := ["אימא", "וכן", "בטומאת", "פיגול", "וכן", "בטומאת", "נותר"]
def paragraph13 : List String := ["סלקא", "דעתך", "אמינא", "הואיל", "וטומאת", "פיגול", "וטומאת", "נותר", "דרבנן", "היא", "כולי", "האי", "בדרבנן", "לא", "עבוד", "רבנן", "קא", "משמע", "לן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev torahLevel2276 (piggulImpurity : Bool) := !piggulImpurity

theorem textualCase  :
    ((words.drop 21).take 5 = ["פיגול", "ונותר", "בדרבנן", "מי", "איכא"]) ∧
    (torahLevel2276 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 7 = ["אימא", "וכן", "בטומאת", "פיגול", "וכן", "בטומאת", "נותר"]) ∧
    (torahLevel2276 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityOfPiggul
