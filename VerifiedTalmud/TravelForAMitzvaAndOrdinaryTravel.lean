import VerifiedTalmud.Catalog
/-! 11a:12–14. Hold travel fixed. The traveler occupied with a commandment is exempt from Shema. Within the two classes of traveler the exclusion leaves the ordinary traveler obligated. No other exemptions are in view. -/
namespace Talmud.TravelForAMitzvaAndOrdinaryTravel
open Catalog

def paragraph12 : List String := ["וב\"ש"]
def paragraph13 : List String := ["ההוא", "מבעי", "להו", "פרט", "לשלוחי", "מצוה"]
def paragraph14 : List String := ["וב\"ה", "אמרי", "ממילא", "ש\"מ", "דאפילו", "בדרך", "נמי", "קרי:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev recite136 (onRoad agent : Bool) := !(onRoad && agent)

theorem textualCase  :
    ((words.drop 0).take 1 = ["וב\"ש"] ∧
     (words.drop 4).take 3 = ["פרט", "לשלוחי", "מצוה"]) ∧
    (recite136 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 7).take 8 = ["וב\"ה", "אמרי", "ממילא", "ש\"מ", "דאפילו", "בדרך", "נמי", "קרי:"]) ∧
    (recite136 true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TravelForAMitzvaAndOrdinaryTravel
