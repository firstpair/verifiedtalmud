import VerifiedTalmud.Catalog
/-! 3b:3–5. The flag marks that Israel does the will of the Omnipresent. Abba Ḥanan, citing Rabbi Elazar (not identified here), says the ark is made by the community when they do His will and by Moses when they do not. The flags mark that “his” (לו) is written and that it is superfluous, since the bull was already ascribed to Aaron. A superfluous “his” teaches that the bull is from his own property. -/
namespace Talmud.ArkOfTheCommunityOrOfMoses
open Catalog

def paragraph3 : List String := ["אבא", "חנן", "אמר", "משום", "ר'", "אלעזר", "כתוב", "אחד", "אומר", "(דברים", "י,", "א)", "ועשית", "לך", "ארון", "עץ", "וכתוב", "אחד", "אומר", "(שמות", "כה,", "י)", "ועשו", "ארון", "עצי", "שטים", "הא", "כיצד", "כאן", "בזמן", "שישראל", "עושין", "רצונו", "של", "מקום", "כאן", "בזמן", "שאין", "עושין", "רצונו", "של", "מקום"]
def paragraph4 : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "בקיחות", "דעלמא", "ועשיות", "דעלמא", "קיחות", "דעלמא", "(שמות", "ל,", "לד)", "קח", "לך", "סמים", "עשיות", "דעלמא", "(במדבר", "י,", "ב)", "עשה", "לך", "שתי", "חצוצרות", "כסף", "אבל", "הנך", "פרושי", "קא", "מפרש", "דמשלך", "הוא", "במלואים", "מכדי", "כתיב", "(ויקרא", "ט,", "ג)", "ואל", "בני", "ישראל", "תדבר", "לאמר", "קחו", "שעיר", "עזים", "לחטאת", "ויאמר", "אל", "אהרן", "קח", "לך", "עגל", "בן", "בקר", "לחטאת", "למה", "לי", "שמע", "מינה", "קח", "לך", "משלך", "הוא"]
def paragraph5 : List String := ["ביום", "הכפורים", "מכדי", "כתיב", "(ויקרא", "טז,", "ג)", "בזאת", "יבא", "אהרן", "אל", "הקדש", "בפר", "בן", "בקר", "לחטאת", "וגו'", "(ויקרא", "טז,", "ה)", "ומאת", "עדת", "בני", "ישראל", "יקח", "שני", "שעירי", "עזים", "לחטאת", "והקריב", "את", "פר", "החטאת", "אשר", "לו", "למה", "לי", "שמע", "מינה", "האי", "לו", "משלו", "הוא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev fromCommunity (p : Person) (doingWill : Bool) : Bool := decide (p = «abba-hanan») && doingWill
abbrev ownBull (loWritten superfluous : Bool) : Bool := loWritten && superfluous

def inPassage (p : Person) : Bool :=
  if p = «abba-hanan» then decide ((words.drop 0).take 2 = ["אבא", "חנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abba-hanan» = true ∧
     (words.drop 28).take 14 = ["כאן", "בזמן", "שישראל", "עושין", "רצונו", "של", "מקום", "כאן", "בזמן", "שאין", "עושין", "רצונו", "של", "מקום"]) ∧
    (fromCommunity «abba-hanan» w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (l s : Bool) :
    (inPassage «abba-hanan» = true ∧
     (words.drop 145).take 6 = ["שמע", "מינה", "האי", "לו", "משלו", "הוא"]) ∧
    (ownBull l s = true ↔ l = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.ArkOfTheCommunityOrOfMoses
