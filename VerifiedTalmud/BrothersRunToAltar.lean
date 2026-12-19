import VerifiedTalmud.Catalog
/-! 28b:8. Run. Sanctified. -/
namespace Talmud.BrothersRunToAltar
open Catalog

def words : List String := ["מתני׳", "ראוהו", "אחיו", "שירד", "והם", "רצים", "ובאים", "מהרו", "וקדשו", "ידיהם", "ורגליהם", "מן", "הכיור", "נטלו", "את", "המגרפות", "ואת", "הצינורות", "ועלו", "לראש", "המזבח"]

abbrev sanctified5120 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["ראוהו", "אחיו", "שירד", "והם", "רצים", "ובאים"]) ∧
    (sanctified5120 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["מהרו", "וקדשו", "ידיהם", "ורגליהם", "מן", "הכיור"]) ∧
    (sanctified5120 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothersRunToAltar
