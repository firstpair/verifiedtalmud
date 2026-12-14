import VerifiedTalmud.Catalog
/-! 52b:5. In a city, until there was time to show it to a money changer. The flags are: in a city, shown to a changer, and the eve of Shabbat passed. In villages, until the eve of Shabbat, when people buy and would notice. -/
namespace Talmud.WornCoinCityAndVillage
open Catalog

def words : List String := ["עד", "מתי", "מותר", "להחזיר", "בכרכים", "עד", "שיראה", "לשולחני", "בכפרים", "עד", "ערבי", "שבתות:", "מאי", "שנא", "בסלע", "דמפליג", "ומאי", "שנא", "בטלית", "דלא", "מפליג"]

abbrev returnable (inCity shownToChanger shabbatEvePassed : Bool) := if inCity then !shownToChanger else !shabbatEvePassed

theorem textualCase (s f : Bool) :
    ((words.drop 4).take 4 = ["בכרכים", "עד", "שיראה", "לשולחני"]) ∧
    (returnable true s f = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (s f : Bool) :
    ((words.drop 8).take 3 = ["בכפרים", "עד", "ערבי"]) ∧
    (returnable false s f = !f) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.WornCoinCityAndVillage
