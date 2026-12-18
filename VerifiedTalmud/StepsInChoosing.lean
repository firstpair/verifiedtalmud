import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63a:10–11. Place the wife one step below one’s own rank and the groomsman one step above it. The flag marks that the calamity is for the sake of Israel, as a warning. -/
namespace Talmud.StepsInChoosing
open Catalog

def paragraph10 : List String := ["טום", "ולא", "תשפיץ", "שפוץ", "ולא", "תיבני", "שכל", "העוסק", "בבנין", "מתמסכן", "קפוץ", "זבין", "ארעא", "מתון", "נסיב", "איתתא", "נחית", "דרגא", "נסיב", "איתתא", "סק", "דרגא", "בחר", "שושבינא"]
def paragraph11 : List String := ["א\"ר", "אלעזר", "בר", "אבינא", "אין", "פורענות", "באה", "לעולם", "אלא", "בשביל", "ישראל", "שנאמר", "(צפניה", "ג,", "ו)", "הכרתי", "גוים", "נשמו", "פנותם", "החרבתי", "חוצותם", "וכתיב", "(צפניה", "ג,", "ז)", "אמרתי", "אך", "תיראי", "אותי", "תקחי", "מוסר"]

def words : List String := paragraph10 ++ paragraph11
abbrev onAccount (israel : Bool) := israel

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-rebbi-abuna» then decide ((words.drop 25).take 3 = ["אלעזר", "בר", "אבינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zephaniah» then decide ((paragraph11.drop 12).take 3 = ["(צפניה", "ג,", "ו)"]) else
  false

theorem textualCase (w m s : Nat) :
    (participant «zephaniah» = true) ∧
    ((inPassage «rebbi-eleazar-b-rebbi-abuna» = true ∧
     (words.drop 16).take 8 = ["נחית", "דרגא", "נסיב", "איתתא", "סק", "דרגא", "בחר", "שושבינא"]) ∧
    (w + 1 = m → m + 1 = s → w + 2 = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i : Bool) :
    (participant «zephaniah» = true) ∧
    ((inPassage «rebbi-eleazar-b-rebbi-abuna» = true ∧
     (words.drop 28).take 7 = ["אין", "פורענות", "באה", "לעולם", "אלא", "בשביל", "ישראל"]) ∧
    (onAccount i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.StepsInChoosing
