import VerifiedTalmud.Catalog
/-! 35b:1. Bread of the land. Not tithe. -/
namespace Talmud.FromYoursNotTithe
open Catalog

def words : List String := ["(במדבר", "טו,", "יט)", "והיה", "באכלכם", "מלחם", "הארץ", "מה", "להלן", "משלכם", "ולא", "משל", "מעשר", "אף", "כאן", "משלכם", "ולא", "משל", "מעשר"]

abbrev tithe4411 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 4 = ["והיה", "באכלכם", "מלחם", "הארץ"]) ∧
    (tithe4411 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["משלכם", "ולא", "משל", "מעשר"]) ∧
    (tithe4411 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromYoursNotTithe
