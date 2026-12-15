import VerifiedTalmud.Catalog
/-! 44a:5. Each flag denotes blindness in that eye. Test whether either side suffices. With the basic category absent, compare the two additional impairments described in the baraita. -/
namespace Talmud.OneEyeAndTheExtendedBlindnessClause
open Catalog

def words : List String := ["תנו", "רבנן", "(ויקרא", "כא,", "יח)", "עור", "בין", "סומא", "בשתי", "עיניו", "בין", "סומא", "באחת", "מעיניו", "חורוור", "והמים", "הקבועין", "מנין", "ת\"ל", "איש", "עור"]

abbrev basic (left right : Bool) := left || right
abbrev expanded (blind spots constant : Bool) := blind || spots || constant

theorem textualCase (r : Bool) :
    ((words.drop 5).take 9 = ["עור", "בין", "סומא", "בשתי", "עיניו", "בין", "סומא", "באחת", "מעיניו"]) ∧
    (basic true r = true ∧ basic r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s c : Bool) :
    ((words.drop 14).take 7 = ["חורוור", "והמים", "הקבועין", "מנין", "ת\"ל", "איש", "עור"]) ∧
    (expanded false s c = true ↔ s = true ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.OneEyeAndTheExtendedBlindnessClause
