import VerifiedTalmud.Catalog
/-! 25b:9. The definite category includes both a sin offering and a definite guilt offering. Their obligation survives the day. Start with both outstanding. The mishna exempts the provisional guilt offering after Yom Kippur and the Gemara then asks for the source. -/
namespace Talmud.DefiniteAndProvisionalOfferingsAfterAtonementDay
open Catalog

def words : List String := ["חייבי", "חטאות", "ואשמות", "ודאין", "כו':", "קתני", "חייבי", "חטאות", "ואשמות", "ודאין", "שעבר", "עליהן", "יוה\"כ", "חייבין", "להביא", "לאחר", "יה\"כ", "חייבי", "אשמות", "תלויין", "פטורין", "מנהני", "מילי"]

abbrev outstanding349 (definite passed : Bool) := definite || !passed

theorem textualCase (p : Bool) :
    ((words.drop 6).take 11 = ["חייבי", "חטאות", "ואשמות", "ודאין", "שעבר", "עליהן", "יוה\"כ", "חייבין", "להביא", "לאחר", "יה\"כ"]) ∧
    (outstanding349 true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 4 = ["חייבי", "אשמות", "תלויין", "פטורין"]) ∧
    (outstanding349 true p ≠ outstanding349 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DefiniteAndProvisionalOfferingsAfterAtonementDay
