import VerifiedTalmud.Catalog
/-! 11a:6–7. In this contrast the middling group invokes death tomorrow. Restrict the model to the two cited responses. The second group expects another day of the same indulgence. Compare expectations alone. -/
namespace Talmud.TwoResponsesToCommunalSufferingInIsaiah
open Catalog

def paragraph6 : List String := ["תניא", "אידך", "בזמן", "שהצבור", "שרוי", "בצער", "אל", "יאמר", "אדם", "אלך", "לביתי", "ואוכל", "ואשתה", "ושלום", "עליך", "נפשי", "ואם", "עושה", "כן", "עליו", "הכתוב", "אומר", "(ישעיהו", "כב,", "יג)", "והנה", "ששון", "ושמחה", "הרוג", "בקר", "ושחוט", "צאן", "אכול", "בשר", "ושתות", "יין", "אכול", "ושתו", "כי", "מחר", "נמות", "מה", "כתיב", "בתריה", "(ישעיהו", "כב,", "יד)", "ונגלה", "באזני", "ה'", "צבאות", "אם", "יכופר", "העון", "הזה", "לכם", "עד", "תמותון"]
def paragraph7 : List String := ["עד", "כאן", "מדת", "בינונים", "אבל", "במדת", "רשעים", "מה", "כתיב", "(ישעיהו", "נו,", "יב)", "אתיו", "אקחה", "יין", "ונסבאה", "שכר", "והיה", "כזה", "יום", "מחר", "מה", "כתיב", "בתריה", "הצדיק", "אבד", "ואין", "איש", "שם", "על", "לב", "כי", "מפני", "הרעה", "נאסף", "הצדיק"]

def words : List String := paragraph6 ++ paragraph7
abbrev citation := «isaiah»
inductive Outlook where | death | repeat deriving DecidableEq
abbrev tomorrow (wicked : Bool) := if wicked then Outlook.repeat else .death

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 22).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 36).take 5 = ["אכול", "ושתו", "כי", "מחר", "נמות"] ∧
     (words.drop 58).take 4 = ["עד", "כאן", "מדת", "בינונים"]) ∧
    (citation = «isaiah» ∧ (tomorrow w = .death ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 62).take 3 = ["אבל", "במדת", "רשעים"] ∧
     (words.drop 75).take 4 = ["והיה", "כזה", "יום", "מחר"]) ∧
    (tomorrow w ≠ tomorrow (!w)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoResponsesToCommunalSufferingInIsaiah
