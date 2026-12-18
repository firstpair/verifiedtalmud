import VerifiedTalmud.Catalog
/-! 26b:8–9. The flag says whether the original owners paid for the field. Each verse covers the case the other misses. -/
namespace Talmud.NotRedeemedAndBoughtFrom
open Catalog

def paragraph8 : List String := ["ואיצטריך", "למיכתב", "לא", "יגאל", "ואיצטריך", "למיכתב", "לאשר", "קנהו", "דאי", "כתב", "רחמנא", "לא", "יגאל", "דלא", "קא", "הדרא", "כלל", "כתב", "רחמנא", "לאשר", "קנהו"]
def paragraph9 : List String := ["ואי", "כתב", "רחמנא", "לאשר", "קנהו", "דלא", "קיהבי", "בעלים", "דמי", "אבל", "הכא", "דיהבי", "בעלים", "דמי", "דתיקום", "בידיהו", "כתב", "רחמנא", "לא", "יגאל"]

def words : List String := paragraph8 ++ paragraph9
abbrev byNotRedeemed2262 (ownerPaid : Bool) := ownerPaid
abbrev byBoughtFrom2262 (ownerPaid : Bool) := !ownerPaid

theorem textualCase  :
    ((words.drop 8).take 9 = ["דאי", "כתב", "רחמנא", "לא", "יגאל", "דלא", "קא", "הדרא", "כלל"]) ∧
    (byNotRedeemed2262 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 30).take 11 = ["אבל", "הכא", "דיהבי", "בעלים", "דמי", "דתיקום", "בידיהו", "כתב", "רחמנא", "לא", "יגאל"]) ∧
    ((byNotRedeemed2262 p || byBoughtFrom2262 p) = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NotRedeemedAndBoughtFrom
