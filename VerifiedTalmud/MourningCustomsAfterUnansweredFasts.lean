import VerifiedTalmud.Catalog
/-! 12b:11. Business, building, planting, betrothals, marriages and greetings, six activities. Rain that falls after Nisan has ended is a sign of a curse. The first flag marks a date after Nisan, the second rain. -/
namespace Talmud.MourningCustomsAfterUnansweredFasts
open Catalog

def words : List String := ["עברו", "אלו", "ולא", "נענו", "ממעטין", "במשא", "ומתן", "בבנין", "ובנטיעה", "באירוסין", "ובנישואין", "ובשאילת", "שלום", "בין", "אדם", "לחבירו", "כבני", "אדם", "הנזופין", "למקום", "היחידים", "חוזרין", "ומתענין", "עד", "שיצא", "ניסן", "יצא", "ניסן", "וירדו", "גשמים", "סימן", "קללה", "שנא'", "(שמואל", "א", "יב,", "יז)", "הלא", "קציר", "חטים", "היום", "וגו':"]

abbrev reduced : List String := ["business", "building", "planting", "betrothals", "marriages", "greetings"]
abbrev rainSign (afterNisan rain : Bool) : String := if afterNisan && rain then "curse" else "none"

theorem textualCase  :
    ((words.drop 4).take 9 = ["ממעטין", "במשא", "ומתן", "בבנין", "ובנטיעה", "באירוסין", "ובנישואין", "ובשאילת", "שלום"]) ∧
    (reduced.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 26).take 6 = ["יצא", "ניסן", "וירדו", "גשמים", "סימן", "קללה"]) ∧
    (rainSign true true = "curse" ∧ rainSign false r = "none") := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MourningCustomsAfterUnansweredFasts
