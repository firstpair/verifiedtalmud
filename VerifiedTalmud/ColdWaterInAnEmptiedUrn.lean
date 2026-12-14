import VerifiedTalmud.Catalog
/-! 41a:9. The first flag says the cold water is put in to be heated, the second that the urn was emptied. Putting in cold water to heat it is forbidden. He may put in cold water to take the chill off it, into the urn or into a cup. -/
namespace Talmud.ColdWaterInAnEmptiedUrn
open Catalog

def words : List String := ["מתני׳", "המיחם", "שפינהו", "לא", "יתן", "לתוכו", "צונן", "בשביל", "שיחמו", "אבל", "נותן", "הוא", "לתוכו", "או", "לתוך", "הכוס", "כדי", "להפשירן:"]

abbrev pourAllowed (toHeat emptied : Bool) := !(toHeat && emptied)

theorem textualCase (h e : Bool) :
    ((words.drop 1).take 8 = ["המיחם", "שפינהו", "לא", "יתן", "לתוכו", "צונן", "בשביל", "שיחמו"]) ∧
    (pourAllowed h e = false ↔ h = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 9).take 8 = ["אבל", "נותן", "הוא", "לתוכו", "או", "לתוך", "הכוס", "כדי"]) ∧
    (pourAllowed false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ColdWaterInAnEmptiedUrn
