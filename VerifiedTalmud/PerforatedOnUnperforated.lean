import VerifiedTalmud.Catalog
/-! 89b:1. Valid teruma. Only after more. -/
namespace Talmud.PerforatedOnUnperforated
open Catalog

def words : List String := ["מאי", "שנא", "מהא", "דתנן", "מן", "הנקוב", "על", "שאין", "נקוב", "תרומתו", "תרומה", "ולא", "תאכל", "עד", "שיוציא", "עליה", "תרומה", "ומעשר", "ממקום", "אחר"]

abbrev teruma3795 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 7 = ["מן", "הנקוב", "על", "שאין", "נקוב", "תרומתו", "תרומה"]) ∧
    (teruma3795 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 9 = ["ולא", "תאכל", "עד", "שיוציא", "עליה", "תרומה", "ומעשר", "ממקום", "אחר"]) ∧
    (teruma3795 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerforatedOnUnperforated
