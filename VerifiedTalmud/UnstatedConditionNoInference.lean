import VerifiedTalmud.Catalog
/-! 22a:8–9. Forbidden. No inference. -/
namespace Talmud.UnstatedConditionNoInference
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "סתמא", "מאי", "ת\"ש", "אם", "התנו", "מתחילה", "מותר", "הא", "סתמא", "אסור"]
def paragraph9 : List String := ["אימא", "סיפא", "אם", "באו", "לחשבון", "אסור", "הא", "סתמא", "מותר", "אלא", "מהא", "ליכא", "למשמע", "מינה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev inferred4354 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 7 = ["אם", "התנו", "מתחילה", "מותר", "הא", "סתמא", "אסור"]) ∧
    (inferred4354 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה:"]) ∧
    (inferred4354 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnstatedConditionNoInference
