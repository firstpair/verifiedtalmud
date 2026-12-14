import VerifiedTalmud.Catalog
/-! 99b:4–7. Two concern Timna and one concerns Reuben. A true first flag marks the title and the second a crown. The title means rule without a crown, so Timna was of royal stock. -/
namespace Talmud.TimnaAndTheMockedVerses
open Catalog

def paragraph4 : List String := ["ת\"ר", "(במדבר", "טו,", "ל)", "והנפש", "אשר", "תעשה", "ביד", "רמה", "זה", "מנשה", "בן", "חזקיה", "שהיה", "יושב", "ודורש", "בהגדות", "של", "דופי"]
def paragraph5 : List String := ["אמר", "וכי", "לא", "היה", "לו", "למשה", "לכתוב", "אלא", "(בראשית", "לו,", "כב)", "ואחות", "לוטן", "תמנע", "ותמנע", "היתה", "פלגש", "לאליפז", "(בראשית", "ל,", "יד)", "וילך", "ראובן", "בימי", "קציר", "חטים", "וימצא", "דודאים", "בשדה", "יצאה", "ב\"ק", "ואמרה", "לו", "(תהלים", "נ,", "כ-כא)", "תשב", "באחיך", "תדבר", "בבן", "אמך", "תתן", "דופי", "אלה", "עשית", "והחרשתי", "דמית", "היות", "אהיה", "כמוך", "אוכיחך", "ואערכה", "לעיניך"]
def paragraph6 : List String := ["ועליו", "מפורש", "בקבלה", "(ישעיהו", "ה,", "יח)", "הוי", "מושכי", "העון", "בחבלי", "השוא", "וכעבות", "העגלה", "חטאה", "מאי", "כעבות", "העגלה", "א\"ר", "אסי", "יצר", "הרע", "בתחלה", "דומה", "לחוט", "של", "כוביא", "ולבסוף", "דומה", "לעבות", "העגלה"]
def paragraph7 : List String := ["דאתן", "עלה", "מיהת", "אחות", "לוטן", "תמנע", "מאי", "היא", "תמנע", "בת", "מלכים", "הואי", "דכתיב", "(בראשית", "לו,", "כט)", "אלוף", "לוטן", "אלוף", "תמנע", "וכל", "אלוף", "מלכותא", "בלא", "תאגא", "היא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev princely (aluf crowned : Bool) := aluf && !crowned

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 10).take 3 = ["מנשה", "בן", "חזקיה"]) else
  if p = «moses» then decide ((words.drop 24).take 1 = ["למשה"]) else
  if p = «rabbi-assi» then decide ((words.drop 90).take 1 = ["אסי"]) else
  if p = «timna» then decide ((words.drop 32).take 1 = ["תמנע"]) else
  false

theorem textualCase (t r : Nat) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «timna» = true ∧
     (words.drop 30).take 7 = ["ואחות", "לוטן", "תמנע", "ותמנע", "היתה", "פלגש", "לאליפז"] ∧
     (words.drop 40).take 5 = ["וילך", "ראובן", "בימי", "קציר", "חטים"]) ∧
    (t = 2 → r = 1 → t + r = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a c : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «timna» = true ∧
     (words.drop 122).take 6 = ["וכל", "אלוף", "מלכותא", "בלא", "תאגא", "היא"]) ∧
    (princely a c = true ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.TimnaAndTheMockedVerses
