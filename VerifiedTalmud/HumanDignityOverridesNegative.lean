import VerifiedTalmud.Catalog
/-! 19b:9. Great. A negative command. -/
namespace Talmud.HumanDignityOverridesNegative
open Catalog

def words : List String := ["ת\"ש", "גדול", "כבוד", "הבריות", "שדוחה", "[את]", "לא", "תעשה", "שבתורה"]

abbrev overrides4826 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["גדול", "כבוד", "הבריות"]) ∧
    (overrides4826 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["שדוחה", "[את]", "לא", "תעשה", "שבתורה"]) ∧
    (overrides4826 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HumanDignityOverridesNegative
