import VerifiedTalmud.Catalog
/-! 82b:4–10. Track the necessary allotment premise for permanent sale, the heifer, the condemned city and house afflictions in order. Treat the impurity canopy and danger to pilgrims as independent grounds in the fifth case. -/
namespace Talmud.JerusalemAndTribalAllotment
open Catalog

def paragraph4 : List String := ["עשרה", "דברים", "נאמרו", "בירושלים", "אין", "הבית", "חלוט", "בה", "ואינה", "מביאה", "עגלה", "ערופה", "ואינה", "נעשית", "עיר", "הנדחת"]
def paragraph5 : List String := ["ואינה", "מטמאה", "בנגעים", "ואין", "מוציאין", "בה", "זיזין", "וגזוזטראות", "ואין", "עושין", "בה", "אשפתות", "ואין", "עושין", "בה", "כבשונות", "ואין", "עושין", "בה", "גנות", "ופרדסות", "חוץ", "מגנות", "וורדין", "שהיו", "מימות", "נביאים", "הראשונים", "ואין", "מגדלים", "בה", "תרנגולין", "ואין", "מלינין", "בה", "את", "המת"]
def paragraph6 : List String := ["אין", "הבית", "חלוט", "בה", "דכתיב", "(ויקרא", "כה,", "ל)", "וקם", "הבית", "אשר", "לו", "חומה", "לצמיתות", "לקונה", "אותו", "לדורותיו", "וקסבר", "לא", "נתחלקה", "ירושלים", "לשבטים"]
def paragraph7 : List String := ["ואינה", "מביאה", "עגלה", "ערופה", "דכתיב", "(דברים", "כא,", "א)", "כי", "ימצא", "חלל", "באדמה", "אשר", "ה'", "אלהיך", "נותן", "לך", "לרשתה", "וירושלים", "לא", "נתחלקה", "לשבטים"]
def paragraph8 : List String := ["ואינה", "נעשית", "עיר", "הנדחת", "דכתיב", "(דברים", "יג,", "יג)", "עריך", "וירושלים", "לא", "נתחלקה", "לשבטים"]
def paragraph9 : List String := ["ואינה", "מטמאה", "בנגעים", "דכתיב", "(ויקרא", "יד,", "לד)", "ונתתי", "נגע", "צרעת", "בבית", "ארץ", "אחוזתכם", "וירושלים", "לא", "נתחלקה", "לשבטים"]
def paragraph10 : List String := ["ואין", "מוציאין", "בה", "זיזין", "וגזוזטראות", "מפני", "אהל", "הטומאה", "ומשום", "דלא", "ליתזקו", "עולי", "רגלים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev propertyRules (allotted : Bool) := [allotted,allotted,allotted,allotted]
abbrev forbidProjection (impurity injury : Bool) := impurity || injury

theorem textualCase  :
    ((words.drop 0).take 4 = ["עשרה", "דברים", "נאמרו", "בירושלים"] ∧
     (words.drop 53).take 5 = ["אין", "הבית", "חלוט", "בה", "דכתיב"] ∧
     (words.drop 75).take 5 = ["ואינה", "מביאה", "עגלה", "ערופה", "דכתיב"] ∧
     (words.drop 97).take 5 = ["ואינה", "נעשית", "עיר", "הנדחת", "דכתיב"] ∧
     (words.drop 110).take 4 = ["ואינה", "מטמאה", "בנגעים", "דכתיב"] ∧
     (words.drop 122).take 5 = ["אחוזתכם", "וירושלים", "לא", "נתחלקה", "לשבטים"]) ∧
    ((propertyRules false).length = 4 ∧ true ∉ propertyRules false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 127).take 13 = ["ואין", "מוציאין", "בה", "זיזין", "וגזוזטראות", "מפני", "אהל", "הטומאה", "ומשום", "דלא", "ליתזקו", "עולי", "רגלים"]) ∧
    (forbidProjection b (!b) = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.JerusalemAndTribalAllotment
