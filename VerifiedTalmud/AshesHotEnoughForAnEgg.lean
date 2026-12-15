import VerifiedTalmud.Catalog
/-! 8a:5. The first flag marks a stove lit on the Festival eve, the second ashes hot enough to roast an egg. Ashes from a fire lit on the eve are prepared. If they are still hot enough to roast an egg, they are permitted. -/
namespace Talmud.AshesHotEnoughForAnEgg
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "כשאמרו", "אפר", "כירה", "מוכן", "הוא", "לא", "אמרו", "אלא", "שהוסק", "מערב", "יו\"ט", "אבל", "הוסק", "ביום", "טוב", "אסור", "ואם", "ראוי", "לצלות", "בו", "ביצה", "מותר"]

abbrev ashesPermitted (litBefore hotForEgg : Bool) : Bool := litBefore || hotForEgg

theorem textualCase (h : Bool) :
    ((words.drop 8).take 6 = ["לא", "אמרו", "אלא", "שהוסק", "מערב", "יו\"ט"]) ∧
    (ashesPermitted true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l : Bool) :
    ((words.drop 19).take 6 = ["ואם", "ראוי", "לצלות", "בו", "ביצה", "מותר"]) ∧
    (ashesPermitted l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AshesHotEnoughForAnEgg
