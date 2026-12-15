import VerifiedTalmud.Catalog
/-! 51b:5. Use Ravina’s proposed wording in the aligned interpretation. Keep the two penalty terms as textual labels. Treat the wording as conventional shorthand for the two marital states in this passage. -/
namespace Talmud.RavinasProposedReversalOfTwoHouseholds
open Catalog

def words : List String := ["אלא", "אמר", "רבינא", "לעולם", "כרבנן", "ואיפוך", "את", "אביה", "בסקילה", "ואת", "חמיה", "בשריפה", "והאי", "דקאמר", "את", "אביה", "סירכא", "בעלמא", "נקט:"]

inductive Household where | father | inLaw deriving DecidableEq
inductive Status where | betrothed | married deriving DecidableEq
abbrev readAs (h : Household) := if h == .father then Status.betrothed else .married
abbrev revised (h : Household) := if h == .father then "בסקילה" else "בשריפה"

theorem textualCase (h : Household) :
    ((words.drop 3).take 9 = ["לעולם", "כרבנן", "ואיפוך", "את", "אביה", "בסקילה", "ואת", "חמיה", "בשריפה"]) ∧
    (revised h = "בסקילה" ↔ readAs h = .betrothed) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Household) :
    ((words.drop 12).take 7 = ["והאי", "דקאמר", "את", "אביה", "סירכא", "בעלמא", "נקט:"]) ∧
    (readAs a = readAs b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavinasProposedReversalOfTwoHouseholds
