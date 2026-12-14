import VerifiedTalmud.Catalog
/-! 20a:9–13. Take the day of the infant’s life and whether it is daytime. The verse says on the eighth day, so circumcision is on the eighth day and by day, not at night. The first flag marks a woman who must count a clean day, the second a case like the man who had a seminal emission, who immerses on the same day. Since she needs counting, she waits until sunrise. -/
namespace Talmud.CircumcisionAfterSunrise
open Catalog

def paragraph9 : List String := ["ולא", "מלין", "וכו':", "דכתיב", "(ויקרא", "יב,", "ג)", "וביום", "השמיני", "ימול:"]
def paragraph10 : List String := ["ולא", "טובלין", "ולא", "מזין", "וכו':", "דכתיב", "(במדבר", "יט,", "יט)", "והזה", "הטהור", "על", "הטמא", "[וגו']", "ביום", "השביעי", "ואיתקש", "טבילה", "להזיה:"]
def paragraph11 : List String := ["וכן", "שומרת", "יום", "כנגד", "יום", "לא", "תטבול", "עד", "שתנץ", "החמה", "וכו':", "פשיטא", "מ\"ש", "שומרת", "יום", "כנגד", "יום", "מכל", "חייבי", "טבילות"]
def paragraph12 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "תיהוי", "כראיה", "ראשונה", "של", "זב", "וראיה", "ראשונה", "של", "זב", "איתקש", "לבעל", "קרי", "דכתיב", "(ויקרא", "טו,", "לב)", "זאת", "תורת", "הזב", "ואשר", "תצא", "ממנו", "שכבת", "זרע", "מה", "בעל", "קרי", "טובל", "ביום", "האי", "נמי", "ליטבול", "ביומיה"]
def paragraph13 : List String := ["והא", "ביממא", "לא", "מצי", "טבלה", "דכתיב", "(ויקרא", "טו,", "כו)", "כל", "ימי", "זובה", "כמשכב", "נדתה", "יהיה", "לה", "בליליא", "מיהת", "ליעביד", "מקצת", "שימור", "ותיטבול", "קמ\"ל", "כיון", "דבעיא", "ספירה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev mayCircumcise (day : Nat) (daytime : Bool) : Bool := decide (day = 8) && daytime
abbrev immerseBeforeSunrise (needsCounting baalKeri : Bool) := baalKeri && !needsCounting

theorem textualCase  :
    ((words.drop 7).take 3 = ["וביום", "השמיני", "ימול:"]) ∧
    (mayCircumcise 8 true = true ∧ mayCircumcise 8 false = false ∧ mayCircumcise 7 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 109).take 3 = ["כיון", "דבעיא", "ספירה"]) ∧
    (immerseBeforeSunrise true b = false ∧ immerseBeforeSunrise false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CircumcisionAfterSunrise
