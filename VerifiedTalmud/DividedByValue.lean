import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7b:16–18. By value, not by the paper: the holder of the dated part pays the difference between a note with a date and one without. The sums are illustrative. The first flag marks a note with a date, the second property already sold to buyers. A dated note collects even from sold property; an undated one does not. -/
namespace Talmud.DividedByValue
open Catalog

def paragraph16 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "לרבי", "אלעזר", "דאמר", "זה", "נוטל", "טופס", "וזה", "נוטל", "תורף", "למה", "ליה", "וכי", "לצור", "ע\"פ", "צלוחיתו", "הוא", "צריך"]
def paragraph17 : List String := ["א\"ל", "לדמי"]
def paragraph18 : List String := ["דאמר", "הכי", "שטרא", "דאית", "ביה", "זמן", "כמה", "שוי", "ודלית", "ביה", "זמן", "כמה", "שוי", "בשטרא", "דאית", "ביה", "זמן", "גבי", "ממשעבדי", "ואידך", "לא", "גבי", "ממשעבדי", "יהיב", "ליה", "היאך", "דביני", "ביני"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev dateWorth (withDate withoutDate : Nat) : Nat := withDate - withoutDate
abbrev collectsFromSold (hasDate sold : Bool) : Bool := hasDate || !sold

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 4).take 1 = ["לרבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 26).take 11 = ["שטרא", "דאית", "ביה", "זמן", "כמה", "שוי", "ודלית", "ביה", "זמן", "כמה", "שוי"]) ∧
    (dateWorth 100 60 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 37).take 10 = ["בשטרא", "דאית", "ביה", "זמן", "גבי", "ממשעבדי", "ואידך", "לא", "גבי", "ממשעבדי"]) ∧
    (collectsFromSold true s = true ∧ collectsFromSold false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DividedByValue
