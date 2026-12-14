import VerifiedTalmud.Catalog
/-! 36b:3. The flags record arrivals from the east and from the west. Outcomes are coded 0 for the western eruv, 1 for the eastern, 2 for free choice and 3 for the town limit. The same coding applies. The model follows the first set of conditions in the Mishnah. -/
namespace Talmud.ConditionalEruvDirections
open Catalog

def words : List String := ["מתני׳", "מתנה", "אדם", "על", "עירובו", "ואומר", "אם", "באו", "נכרים", "מן", "המזרח", "עירובי", "למערב", "מן", "המערב", "עירובי", "למזרח", "אם", "באו", "לכאן", "ולכאן", "למקום", "שארצה", "אלך", "לא", "באו", "לא", "לכאן", "ולא", "לכאן", "הריני", "כבני", "עירי"]

abbrev outcome (east west : Bool) : Nat := match east, west with | true, false => 0 | false, true => 1 | true, true => 2 | false, false => 3

theorem textualCase (e w : Bool) :
    ((words.drop 17).take 7 = ["אם", "באו", "לכאן", "ולכאן", "למקום", "שארצה", "אלך"]) ∧
    (outcome e w = 2 ↔ e = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (e w : Bool) :
    ((words.drop 24).take 9 = ["לא", "באו", "לא", "לכאן", "ולא", "לכאן", "הריני", "כבני", "עירי"]) ∧
    (outcome e w = 3 ↔ e = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.ConditionalEruvDirections
