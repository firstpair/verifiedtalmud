import VerifiedTalmud.Catalog
/-! 21a:3. The flags mark nape pinching and a sin offering. He cuts through the spine to the gullet or windpipe and then one siman or most of one. The flags mark nape pinching and a burnt offering, where both simanim, or most of each, are severed. -/
namespace Talmud.PinchingTheBirdOfferings
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "כיצד", "מולקין", "חטאת", "העוף", "חותך", "שדרה", "ומפרקת", "בלא", "רוב", "בשר", "עד", "שמגיע", "לוושט", "או", "לקנה", "הגיע", "לוושט", "או", "לקנה", "חותך", "סימן", "אחד", "או", "רובו", "ורוב", "בשר", "עמו", "ובעולה", "שנים", "או", "רוב", "שנים"]

abbrev sinSevers (pinched sinOffering : Bool) := pinched && sinOffering
abbrev burntSevers (pinched burnt : Bool) := pinched && burnt

theorem textualCase (s : Bool) :
    ((words.drop 18).take 9 = ["הגיע", "לוושט", "או", "לקנה", "חותך", "סימן", "אחד", "או", "רובו"]) ∧
    (sinSevers true true = true ∧ sinSevers false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    ((words.drop 30).take 5 = ["ובעולה", "שנים", "או", "רוב", "שנים"]) ∧
    (burntSevers true true = true ∧ burntSevers p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PinchingTheBirdOfferings
