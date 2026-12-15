import VerifiedTalmud.Catalog
/-! 13a:3. Assume the reported tradition for grain. Third means reaching one third before Rosh Hashanah. Give a logical counterexample to the converse of the premise used for the outgoing year. -/
namespace Talmud.FestivalHarvestAndTheEarlierThird
open Catalog

def words : List String := ["אלא", "מאי", "אסיף", "קציר", "וקים", "להו", "לרבנן", "דכל", "תבואה", "שנקצרה", "בחג", "בידוע", "שהביאה", "שליש", "לפני", "ראש", "השנה", "וקא", "קרי", "לה", "בצאת", "השנה"]

abbrev tradition (harvest third : Bool) := harvest = true → third = true

theorem textualCase (t : Bool) (h : tradition true t) :
    ((words.drop 7).take 10 = ["דכל", "תבואה", "שנקצרה", "בחג", "בידוע", "שהביאה", "שליש", "לפני", "ראש", "השנה"]) ∧
    (t = true) := by
  refine ⟨by decide, ?_⟩
  exact h rfl

theorem consequence  :
    ((words.drop 17).take 5 = ["וקא", "קרי", "לה", "בצאת", "השנה"]) ∧
    (tradition false true ∧ ¬ tradition true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalHarvestAndTheEarlierThird
