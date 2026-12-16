import VerifiedTalmud.Catalog
/-! 15b:20. The phrase repeats the generation term, first with a prefix and then without it. For a field with an eder the teaching also asserts preservation of the fruit. Record the three claims as the teaching presents them. -/
namespace Talmud.TheEderTreeAndThePreservationOfAField
open Catalog

def words : List String := ["אי", "נמי", "אדרא", "כשמיה", "כדאמרי", "אינשי", "מאי", "אדרא", "דקיימא", "לדרי", "דרי", "תניא", "נמי", "הכי", "שדה", "שיש", "בה", "אדר", "אינה", "נגזלת", "ואינה", "נחמסת", "ופירותיה", "משתמרין"]

abbrev protection116 (taken seized fruitKept : Bool) := taken = false ∧ seized = false ∧ fruitKept = true

theorem textualCase  :
    ((words.drop 6).take 5 = ["מאי", "אדרא", "דקיימא", "לדרי", "דרי"]) ∧
    (words[9]!.toList.drop 1 = words[10]!.toList ∧ words[10]? = some "דרי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 14).take 10 = ["שדה", "שיש", "בה", "אדר", "אינה", "נגזלת", "ואינה", "נחמסת", "ופירותיה", "משתמרין"]) ∧
    (protection116 false false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheEderTreeAndThePreservationOfAField
