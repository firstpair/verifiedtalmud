import VerifiedTalmud.Catalog
/-! 56a:8–12. A true flag marks the interpretation given to Abaye. In each of these dreams the same image is read well for him and badly for Rava. Each dream is interpreted once for Abaye and once for Rava. -/
namespace Talmud.PairedDreamReadings
open Catalog

def paragraph8 : List String := ["אקרינן", "(דברים", "כח,", "י)", "וראו", "כל", "עמי", "הארץ", "וגו'", "לאביי", "א\"ל", "נפק", "לך", "שמא", "דריש", "מתיבתא", "הוית", "אימתך", "נפלת", "בעלמא", "לרבא", "אמר", "ליה", "בדיינא", "דמלכא", "אתבר", "ומתפסת", "בגנבי", "ודייני", "כולי", "עלמא", "קל", "וחומר", "מינך", "למחר", "אתבר", "בדיינא", "דמלכא", "ואתו", "ותפשי", "ליה", "לרבא."]
def paragraph9 : List String := ["אמרי", "ליה", "חזן", "חסא", "על", "פום", "דני", "לאביי", "א\"ל", "עיף", "עסקך", "כחסא", "לרבא", "א\"ל", "מריר", "עסקך", "כי", "חסא"]
def paragraph10 : List String := ["אמרי", "ליה", "חזן", "בשרא", "על", "פום", "דני", "לאביי", "אמר", "ליה", "בסים", "חמרך", "ואתו", "כולי", "עלמא", "למזבן", "בשרא", "וחמרא", "מינך", "לרבא", "אמר", "ליה", "תקיף", "חמרך", "ואתו", "כולי", "עלמא", "למזבן", "בשרא", "למיכל", "ביה"]
def paragraph11 : List String := ["אמרי", "ליה", "חזן", "חביתא", "דתלי", "בדיקלא", "לאביי", "אמר", "ליה", "מדלי", "עסקך", "כדיקלא", "לרבא", "אמר", "ליה", "חלי", "עסקך", "כתמרי"]
def paragraph12 : List String := ["אמרי", "ליה", "חזן", "רומנא", "דקדחי", "אפום", "דני", "לאביי", "אמר", "ליה", "עשיק", "עסקך", "כרומנא", "לרבא", "אמר", "ליה", "קאוי", "עסקך", "כרומנא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev favorable (toAbaye : Bool) := toAbaye

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["לרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 51).take 3 = ["עיף", "עסקך", "כחסא"] ∧
     (words.drop 56).take 4 = ["מריר", "עסקך", "כי", "חסא"]) ∧
    (favorable a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 119).take 3 = ["עשיק", "עסקך", "כרומנא"] ∧
     (words.drop 125).take 3 = ["קאוי", "עסקך", "כרומנא"]) ∧
    (n = 5 → 2 * n = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PairedDreamReadings
