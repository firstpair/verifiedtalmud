import VerifiedTalmud.Catalog
/-! 14b:2. The objection treats the restriction before sunset as already established by Torah. Hence this disqualification cannot be counted as newly instituted in the list. For an established disqualification only the source of authority determines exclusion from the proposed new decrees. -/
namespace Talmud.RemovingTheDayImmersantFromTheDecrees
open Catalog

def words : List String := ["וטבול", "יום", "טבול", "יום", "דאורייתא", "הוא", "דכתיב", "(ויקרא", "כב,", "ז)", "ובא", "השמש", "וטהר", "סמי", "מכאן", "טבול", "יום"]

abbrev newDecree833 (disqualifies torah : Bool) := disqualifies && !torah

theorem textualCase (d : Bool) :
    ((words.drop 2).take 11 = ["טבול", "יום", "דאורייתא", "הוא", "דכתיב", "(ויקרא", "כב,", "ז)", "ובא", "השמש", "וטהר"]) ∧
    (newDecree833 d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    ((words.drop 13).take 4 = ["סמי", "מכאן", "טבול", "יום"]) ∧
    (newDecree833 true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RemovingTheDayImmersantFromTheDecrees
