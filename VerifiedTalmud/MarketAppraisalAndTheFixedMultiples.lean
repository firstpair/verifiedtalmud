import VerifiedTalmud.Catalog
/-! 84b:3–5. Model an accessible valuation or a fixed amount as satisfying the proposed test. The objection points to market evidence on both sides. Hold the principal known. If a fixed calculation suffices for delegated authority, the same test includes these payments independently of a further appraisal. This is the objection. -/
namespace Talmud.MarketAppraisalAndTheFixedMultiples
open Catalog

def paragraph3 : List String := ["אמרי", "כי", "קא", "עבדינן", "שליחותייהו", "במידי", "דקים", "לן", "בגויה", "במידי", "דלא", "קים", "לן", "בגויה", "לא", "עבדינן", "שליחותייהו"]
def paragraph4 : List String := ["אמרי", "שור", "בשור", "ושור", "באדם", "נמי", "לא", "קים", "לן", "בגויה", "אלא", "פוק", "חזי", "היכא", "מזדבני", "תורא", "בשוקא", "אדם", "באדם", "ואדם", "בשור", "נמי", "פוק", "חזי", "היכא", "מזדבני", "עבדי", "בשוקא"]
def paragraph5 : List String := ["ועוד", "תשלום", "כפל", "ותשלום", "ארבעה", "וחמשה", "דקיצי", "נעבד", "שליחותייהו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev determinate112 (market fixed : Bool) := market || fixed

theorem textualCase (a b : Bool) :
    ((words.drop 5).take 4 = ["במידי", "דקים", "לן", "בגויה"] ∧
     (words.drop 28).take 6 = ["פוק", "חזי", "היכא", "מזדבני", "תורא", "בשוקא"] ∧
     (words.drop 39).take 6 = ["פוק", "חזי", "היכא", "מזדבני", "עבדי", "בשוקא"]) ∧
    (determinate112 true a = determinate112 true b ∧ determinate112 true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m : Bool) :
    ((words.drop 45).take 9 = ["ועוד", "תשלום", "כפל", "ותשלום", "ארבעה", "וחמשה", "דקיצי", "נעבד", "שליחותייהו"]) ∧
    (determinate112 m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MarketAppraisalAndTheFixedMultiples
