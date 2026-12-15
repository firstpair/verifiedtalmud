import VerifiedTalmud.Catalog
/-! 115b:17–18. The first flag marks sources that grow from the ground, the second a target that does. The sources share growing from the ground, which meat and milk do not. The same refutation applies to the vineyard alone; it would fail only if the target too grew from the ground. -/
namespace Talmud.CommonDenominatorFromTheGround
open Catalog

def paragraph17 : List String := ["אי", "הכי", "תיתי", "במה", "הצד", "משום", "דאיכא", "למיפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "גדולי", "קרקע"]
def paragraph18 : List String := ["אי", "הכי", "השתא", "נמי", "איכא", "למיפרך", "מה", "לכלאי", "הכרם", "שכן", "גדולי", "קרקע"]

def words : List String := paragraph17 ++ paragraph18
abbrev refutable (sourcesFromGround targetFromGround : Bool) : Bool := sourcesFromGround && !targetFromGround

theorem textualCase  :
    ((words.drop 5).take 10 = ["משום", "דאיכא", "למיפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "גדולי", "קרקע"]) ∧
    (refutable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 15).take 9 = ["אי", "הכי", "השתא", "נמי", "איכא", "למיפרך", "מה", "לכלאי", "הכרם"]) ∧
    (refutable s true = false ∧ refutable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CommonDenominatorFromTheGround
