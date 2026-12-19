import VerifiedTalmud.Catalog
/-! 20b:16–17. Perhaps. The lender. -/
namespace Talmud.LenderConfirmsHisDeed
open Catalog

def paragraph16 : List String := ["דלמא", "למכתבנהו", "אזלי", "דכתיבי", "בתלת", "ידי", "ספרי"]
def paragraph17 : List String := ["ודלמא", "לקיומינהו", "אזלי", "מלוה", "מקיים", "שטריה", "לוה", "לא", "מקיים", "שטריה:"]

def words : List String := paragraph16 ++ paragraph17
abbrev confirms3755 (lender : Bool) : Bool := lender

theorem textualCase  :
    ((words.drop 0).take 3 = ["דלמא", "למכתבנהו", "אזלי"]) ∧
    (confirms3755 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["מלוה", "מקיים", "שטריה", "לוה", "לא", "מקיים", "שטריה:"]) ∧
    (confirms3755 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LenderConfirmsHisDeed
