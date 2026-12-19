import VerifiedTalmud.Catalog
/-! 86b:12. Nothing. A rabbinic concern. -/
namespace Talmud.MerelyRabbinicConcern
open Catalog

def words : List String := ["תתיבם", "ואין", "בכך", "כלום", "חששא", "דרבנן", "היא"]

abbrev rabbinic3603 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["תתיבם", "ואין", "בכך", "כלום"]) ∧
    (rabbinic3603 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["חששא", "דרבנן", "היא"]) ∧
    (rabbinic3603 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MerelyRabbinicConcern
