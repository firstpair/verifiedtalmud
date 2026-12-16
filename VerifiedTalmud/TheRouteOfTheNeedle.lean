import VerifiedTalmud.Catalog
/-! 48b:4. Both views reject disqualification for internal loss alone. The predicate isolates the membrane issue in the needle case. With internal damage held fixed, the airway account preserves the membrane while the other account entails perforation. -/
namespace Talmud.TheRouteOfTheNeedle
open Catalog

def words : List String := ["לימא", "בהא", "קמיפלגי", "דמר", "סבר", "חסרון", "מבפנים", "שמיה", "חסרון", "ומר", "סבר", "לא", "שמיה", "חסרון", "לא", "דכולי", "עלמא", "חסרון", "מבפנים", "לא", "שמיה", "חסרון", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "סמפונא", "נקט", "ואתאי", "ומר", "סבר", "נקובי", "נקיב", "ואתאי"]

abbrev defect344 (inside perforated : Bool) := if perforated then "membrane" else if inside then "internal only" else "none"
abbrev disqualifies344 (inside perforated : Bool) := defect344 inside perforated == "membrane"

theorem textualCase (i : Bool) :
    ((words.drop 15).take 7 = ["דכולי", "עלמא", "חסרון", "מבפנים", "לא", "שמיה", "חסרון"]) ∧
    (disqualifies344 i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    ((words.drop 25).take 10 = ["מר", "סבר", "סמפונא", "נקט", "ואתאי", "ומר", "סבר", "נקובי", "נקיב", "ואתאי"]) ∧
    (disqualifies344 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheRouteOfTheNeedle
