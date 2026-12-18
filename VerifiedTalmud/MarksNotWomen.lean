import VerifiedTalmud.Catalog
/-! 115b:1. The flag says whether marks were given. On the marks, not on the women. -/
namespace Talmud.MarksNotWomen
open Catalog

def words : List String := ["וחזינהו", "לאלתר", "וקאמרי", "סימנין", "דלאו", "עלייהו", "סמכינן", "אלא", "אסימנים"]

abbrev relied2797 (marks : Bool) : Bool := marks

theorem textualCase  :
    ((words.drop 0).take 4 = ["וחזינהו", "לאלתר", "וקאמרי", "סימנין"]) ∧
    (relied2797 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["דלאו", "עלייהו", "סמכינן", "אלא", "אסימנים"]) ∧
    (relied2797 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarksNotWomen
