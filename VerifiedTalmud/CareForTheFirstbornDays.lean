import VerifiedTalmud.Catalog
/-! 26b:16–17. The first flag selects Rabbi Yose’s view, which gives three months, ninety days, for small animals; the second marks a large animal. Before the tending period ends, giving it would look like payment to a priest who helps at the threshing floors. The first number is the day the priest asks, the second the length of the tending period; for a small animal on the first view the period is thirty days. -/
namespace Talmud.CareForTheFirstbornDays
open Catalog

def paragraph16 : List String := ["מכאן", "אמרו", "עד", "כמה", "ישראל", "חייבין", "להטפל", "בבכור", "בבהמה", "דקה", "שלשים", "יום", "בגסה", "חמשים", "יום", "רבי", "יוסי", "אומר", "בדקה", "שלשה", "חדשים", "מפני", "שטפולה", "מרובה", "תנא", "מפני", "ששיניה", "דקות:"]
def paragraph17 : List String := ["אם", "אמר", "לו", "הכהן", "בתוך", "הזמן", "תנהו", "לי", "הרי", "זה", "לא", "יתן", "לו:", "מאי", "טעמא", "אמר", "רב", "ששת", "מפני", "שנראה", "ככהן", "המסייע", "בבית", "הגרנות"]

def words : List String := paragraph16 ++ paragraph17
abbrev careDays (yoseView large : Bool) : Nat := if large then 50 else if yoseView then 90 else 30
abbrev mayGiveNow (day period : Nat) : Bool := decide (period ≤ day)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 4 = ["רבי", "יוסי", "אומר", "בדקה"]) else
  if p = «rav-sheshet» then decide ((words.drop 43).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 7 = ["בבהמה", "דקה", "שלשים", "יום", "בגסה", "חמשים", "יום"]) ∧
    (careDays false false = 30 ∧ careDays false true = 50 ∧ careDays true false = 90) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 46).take 6 = ["מפני", "שנראה", "ככהן", "המסייע", "בבית", "הגרנות"]) ∧
    (mayGiveNow 10 30 = false ∧ mayGiveNow 30 30 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CareForTheFirstbornDays
