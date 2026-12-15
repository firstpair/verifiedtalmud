import VerifiedTalmud.Catalog
/-! 60b:3–4. After the Shema in bed one says the blessing “Who casts the bonds of sleep upon my eyes”. The first flag is lying down; the second being awake. On waking one says “My God, the soul You placed within me is pure”. The first flag is waking; the second lying down. -/
namespace Talmud.PrayersOnLyingDownAndOnWaking
open Catalog

def paragraph3 : List String := ["הנכנס", "לישן", "על", "מטתו", "אומר", "משמע", "ישראל", "עד", "והיה", "אם", "שמוע", "ואומר", "ברוך", "המפיל", "חבלי", "שינה", "על", "עיני", "ותנומה", "על", "עפעפי", "ומאיר", "לאישון", "בת", "עין", "יהי", "רצון", "מלפניך", "ה'", "אלהי", "שתשכיבני", "לשלום", "ותן", "חלקי", "בתורתך", "ותרגילני", "לידי", "מצוה", "ואל", "תרגילני", "לידי", "עבירה", "ואל", "תביאני", "לידי", "חטא", "ולא", "לידי", "עון", "ולא", "לידי", "נסיון", "ולא", "לידי", "בזיון", "וישלוט", "בי", "יצר", "טוב", "ואל", "ישלוט", "בי", "יצר", "הרע", "ותצילני", "מפגע", "רע", "ומחלאים", "רעים", "ואל", "יבהלוני", "חלומות", "רעים", "והרהורים", "רעים", "ותהא", "מטתי", "שלמה", "לפניך", "והאר", "עיני", "פן", "אישן", "המות", "ברוך", "אתה", "ה'", "המאיר", "לעולם", "כולו", "בכבודו"]
def paragraph4 : List String := ["כי", "מתער", "אומר", "אלהי", "נשמה", "שנתת", "בי", "טהורה", "אתה", "יצרתה", "בי", "אתה", "נפחתה", "בי", "ואתה", "משמרה", "בקרבי", "ואתה", "עתיד", "ליטלה", "ממני", "ולהחזירה", "בי", "לעתיד", "לבא", "כל", "זמן", "שהנשמה", "בקרבי", "מודה", "אני", "לפניך", "ה'", "אלהי", "ואלהי", "אבותי", "רבון", "כל", "העולמים", "אדון", "כל", "הנשמות", "ברוך", "אתה", "ה'", "המחזיר", "נשמות", "לפגרים", "מתים"]

def words : List String := paragraph3 ++ paragraph4
abbrev sayHamapil (lyingDown awake : Bool) : Bool := lyingDown && !awake
abbrev sayElohaiNeshama (awakens lyingDown : Bool) : Bool := awakens && !lyingDown

theorem textualCase (l : Bool) :
    ((words.drop 11).take 7 = ["ואומר", "ברוך", "המפיל", "חבלי", "שינה", "על", "עיני"]) ∧
    (sayHamapil true false = true ∧ sayHamapil l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 91).take 5 = ["כי", "מתער", "אומר", "אלהי", "נשמה"]) ∧
    (sayElohaiNeshama true false = true ∧ sayElohaiNeshama false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PrayersOnLyingDownAndOnWaking
