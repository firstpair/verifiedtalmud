import VerifiedTalmud.Catalog
/-! 51a:11–12. The first flag marks one who knows the wares, the second one who acquires. Had the Torah written only the seller, one would say he is warned because he knows his merchandise. Had it written only the buyer, one would say he is warned because he acquires, whereas the seller loses. Each reason covers one party only, so both verses are needed. -/
namespace Talmud.BuyerAndSellerBothWarned
open Catalog

def paragraph11 : List String := ["ואיצטריך", "למכתב", "לוקח", "ואיצטריך", "למכתב", "מוכר", "דאי", "כתב", "רחמנא", "מוכר", "משום", "דקים", "ליה", "בזבינתיה", "אבל", "לוקח", "דלא", "קים", "ליה", "בזבינתיה", "אימא", "לא", "אזהריה", "רחמנא", "בלא", "תונו"]
def paragraph12 : List String := ["ואי", "כתב", "רחמנא", "לוקח", "משום", "דקא", "קני", "דאמרי", "אינשי", "זבנית", "קנית", "אבל", "מוכר", "דאבודי", "קא", "מוביד", "דאמרי", "אינשי", "זבין", "אוביד", "אימא", "לא", "אזהריה", "רחמנא", "בלא", "תונו", "צריכא:"]

def words : List String := paragraph11 ++ paragraph12
abbrev warned (knowsWares acquires : Bool) : Bool := knowsWares || acquires

theorem textualCase  :
    ((words.drop 6).take 8 = ["דאי", "כתב", "רחמנא", "מוכר", "משום", "דקים", "ליה", "בזבינתיה"]) ∧
    (warned true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 5 = ["אבל", "מוכר", "דאבודי", "קא", "מוביד"]) ∧
    (warned false true = true ∧ warned false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuyerAndSellerBothWarned
