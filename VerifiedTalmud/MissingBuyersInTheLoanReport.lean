import VerifiedTalmud.Catalog
/-! 158b:7. Model the two objections as necessary checks on the first report. Even given a sale, debtor status alone supplies no affirmative claim. The buyers need a sale independently of standing. The revised wording at 159a:1 substitutes a sale for the loan but leaves a further legal difficulty. -/
namespace Talmud.MissingBuyersInTheLoanReport
open Catalog

def words : List String := ["שלחו", "מתם", "בן", "שלוה", "בנכסי", "אביו", "בחיי", "אביו", "ומת", "בנו", "מוציא", "מיד", "הלקוחות", "וזו", "היא", "שקשה", "בדיני", "ממונות", "לוה", "מאי", "מפיק", "ועוד", "לקוחות", "מאי", "עבידתיה", "אלא", "אי", "איתמר", "הכי"]

abbrev coherent2122 (loan sale claim : Bool) := (!loan || claim) && sale

theorem textualCase (s c : Bool) :
    ((words.drop 18).take 3 = ["לוה", "מאי", "מפיק"]) ∧
    (coherent2122 true s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (l s : Bool) :
    ((words.drop 21).take 4 = ["ועוד", "לקוחות", "מאי", "עבידתיה"]) ∧
    (coherent2122 l s true = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.MissingBuyersInTheLoanReport
