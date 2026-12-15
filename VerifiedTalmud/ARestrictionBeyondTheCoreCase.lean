import VerifiedTalmud.Catalog
/-! 46a:17. Set direct application to false and the related case to true. The comparison tracks the added scope of the decree. The analogy distinguishes the core prohibition from keeping distance. Nearby denotes the extra case in the illustration. -/
namespace Talmud.ARestrictionBeyondTheCoreCase
open Catalog

def words : List String := ["ועל", "יינם", "משום", "יין", "נסך", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]

abbrev restricted (precaution direct nearby : Bool) := direct || (precaution && nearby)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 5 = ["ועל", "יינם", "משום", "יין", "נסך"]) ∧
    (restricted p false true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d n : Bool) :
    ((words.drop 6).take 9 = ["לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]) ∧
    (restricted true d n ≠ restricted false d n ↔ d = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.ARestrictionBeyondTheCoreCase
