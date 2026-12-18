import VerifiedTalmud.Catalog
/-! 9b:12. The wording is questioned. From his anointment. -/
namespace Talmud.PriestWhoMovedOn
open Catalog

def words : List String := ["גמ׳", "השתא", "יש", "לומר", "עבר", "ממשיחותו"]

abbrev movedOn3342 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["גמ׳", "השתא", "יש", "לומר"]) ∧
    (movedOn3342 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["עבר", "ממשיחותו"]) ∧
    (movedOn3342 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestWhoMovedOn
