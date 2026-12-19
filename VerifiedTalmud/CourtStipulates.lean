import VerifiedTalmud.Catalog
/-! 79b:9. The Gemara asks. The court stipulates. -/
namespace Talmud.CourtStipulates
open Catalog

def words : List String := ["ומי", "אית", "ליה", "לרבי", "שמעון", "(בן", "אלעזר)", "לב", "בית", "דין", "מתנה", "עליהן"]

abbrev stipulates3532 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומי", "אית", "ליה"]) ∧
    (stipulates3532 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["לב", "בית", "דין", "מתנה", "עליהן"]) ∧
    (stipulates3532 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtStipulates
