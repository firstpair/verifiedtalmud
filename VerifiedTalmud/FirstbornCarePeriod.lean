import VerifiedTalmud.Catalog
/-! 26b:8–9. Thirty days for a small animal and fifty for a large one; Rabbi Yose says three months, ninety days, for a small one. Rabbi Yose is the Tanna Rabbi Yose ben Ḥalafta. Within its first year he may keep it all twelve months; after twelve months only thirty days more. -/
namespace Talmud.FirstbornCarePeriod
open Catalog

def paragraph8 : List String := ["מתני׳", "עד", "כמה", "ישראל", "חייבין", "ליטפל", "בבכור", "בדקה", "שלשים", "יום", "ובגסה", "חמשים", "יום", "ר'", "יוסי", "אומר", "בדקה", "שלשה", "חדשים", "אמר", "לו", "הכהן", "בתוך", "הזמן", "תנהו", "לי", "הרי", "זה", "לא", "יתננו", "לו", "ואם", "בעל", "מום", "הוא", "ואמר", "לו", "תנהו", "לי", "שאוכלנו", "מותר", "ובשעת", "המקדש", "אם", "היה", "תמים", "אמר", "לו", "תן", "ואקרבנו", "מותר"]
def paragraph9 : List String := ["הבכור", "נאכל", "שנה", "בשנה", "בין", "תם", "בין", "בעל", "מום", "שנאמר", "(דברים", "טו,", "כ)", "לפני", "ה'", "אלהיך", "תאכלנו", "שנה", "בשנה", "נולד", "לו", "מום", "בתוך", "שנתו", "רשאי", "לקיימו", "כל", "שנים", "עשר", "חדש", "לאחר", "י\"ב", "חדש", "אינו", "רשאי", "לקיימו", "אלא", "ל'", "יום:"]

def words : List String := paragraph8 ++ paragraph9
abbrev careDays (large yoseView : Bool) : Nat := if large then 50 else if yoseView then 90 else 30
abbrev mayKeep (afterYear : Bool) (days : Nat) : Bool := !afterYear || days ≤ 30

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 6 = ["בדקה", "שלשים", "יום", "ובגסה", "חמשים", "יום"]) ∧
    (careDays false false = 30 ∧ careDays true false = 50 ∧ careDays false true = 90) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 84).take 6 = ["אינו", "רשאי", "לקיימו", "אלא", "ל'", "יום:"]) ∧
    (mayKeep true 30 = true ∧ mayKeep true 31 = false ∧ mayKeep false 300 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornCarePeriod
