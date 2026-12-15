import VerifiedTalmud.Catalog
/-! 81a:11–15. Hold the other conditions for karet fixed and consider labor or failure to fast. Excluding this sanction grants no permission. Record the separate labor and affliction warnings for the day itself. The argument from labor excludes the extension from this warning. -/
namespace Talmud.CoreDayAndExtensionsOfAffliction
open Catalog

def paragraph11 : List String := ["ותנא", "מייתי", "לה", "מהכא", "(במדבר", "כט,", "ז)", "ועניתם", "את", "נפשותיכם", "וכל", "מלאכה", "לא", "תעשו", "יכול", "יהא", "ענוש", "על", "תוספת", "מלאכה", "ת\"ל", "(ויקרא", "כג,", "ל)", "וכל", "הנפש", "אשר", "תעשה", "כל", "מלאכה", "בעצם", "היום", "הזה", "על", "עיצומו", "של", "יום", "ענוש", "כרת", "ואינו", "ענוש", "כרת", "על", "תוספת", "מלאכה"]
def paragraph12 : List String := ["יכול", "לא", "יהא", "ענוש", "כרת", "על", "תוספת", "מלאכה", "אבל", "יהא", "ענוש", "כרת", "על", "תוספת", "עינוי", "ת\"ל", "(ויקרא", "כג,", "כט)", "כי", "כל", "הנפש", "אשר", "לא", "תעונה", "בעצם", "היום", "הזה", "ונכרתה", "על", "עיצומו", "של", "יום", "ענוש", "כרת", "ואינו", "ענוש", "כרת", "על", "תוספת", "עינוי"]
def paragraph13 : List String := ["יכול", "לא", "יהא", "בכלל", "עונש", "אבל", "יהא", "מוזהר", "על", "תוספת", "מלאכה", "ת\"ל", "(ויקרא", "כג,", "כח)", "וכל", "מלאכה", "לא", "תעשו", "בעצם", "היום", "הזה", "על", "עיצומו", "של", "יום", "הוא", "מוזהר", "ואינו", "מוזהר", "על", "תוספת", "מלאכה"]
def paragraph14 : List String := ["יכול", "לא", "יהא", "מוזהר", "על", "תוספת", "מלאכה", "אבל", "יהא", "מוזהר", "על", "תוספת", "עינוי", "ודין", "הוא", "ומה", "מלאכה", "שנוהגת", "בשבתות", "וי\"ט", "אינו", "מוזהר", "עליה", "עינוי", "שאינו", "נוהג", "בשבתות", "וי\"ט", "אינו", "דין", "שלא", "יהא", "מוזהר", "עליו"]
def paragraph15 : List String := ["אבל", "אזהרה", "לעינוי", "של", "יום", "עצמו", "לא", "למדנו", "מניין", "לא", "יאמר", "עונש", "במלאכה", "דגמר", "מעינוי", "ומה", "עינוי", "שאינו", "נוהג", "בשבתות", "וי\"ט", "ענוש", "כרת", "מלאכה", "שנוהגת", "בשבתות", "וימים", "טובים", "לא", "כל", "שכן", "למה", "נאמר", "מופנה", "להקיש", "ולדון", "ממנו", "גזרה", "שוה", "נאמר", "עונש", "בעינוי", "ונאמר", "עונש", "במלאכה", "מה", "מלאכה", "לא", "ענש", "אלא", "אם", "כן", "הזהיר", "אף", "עינוי", "לא", "ענש", "אלא", "אם", "כן", "הזהיר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev karetScope (core labor failedFast : Bool) := core && (labor || failedFast)
abbrev warningScope (core laborWarning fastingWarning : Bool) := (core && laborWarning) || (core && fastingWarning)

theorem textualCase (c l f : Bool) :
    ((words.drop 33).take 12 = ["על", "עיצומו", "של", "יום", "ענוש", "כרת", "ואינו", "ענוש", "כרת", "על", "תוספת", "מלאכה"] ∧
     (words.drop 80).take 6 = ["ואינו", "ענוש", "כרת", "על", "תוספת", "עינוי"]) ∧
    ((l || f) = true → (karetScope c l f = false ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> cases f <;> decide

theorem consequence (c : Bool) :
    ((words.drop 114).take 5 = ["ואינו", "מוזהר", "על", "תוספת", "מלאכה"] ∧
     (words.drop 147).take 6 = ["אינו", "דין", "שלא", "יהא", "מוזהר", "עליו"] ∧
     (words.drop 206).take 8 = ["אף", "עינוי", "לא", "ענש", "אלא", "אם", "כן", "הזהיר"]) ∧
    (warningScope c true false = warningScope c false true ∧ warningScope c false true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoreDayAndExtensionsOfAffliction
