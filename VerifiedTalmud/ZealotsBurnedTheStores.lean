import VerifiedTalmud.Catalog
/-! 56a:10. The first flag marks making peace with the Romans, the second making war. The Sages proposed going out to make peace; the zealots wanted war. The first flag marks that the zealots burned the stores of wheat and barley, the second the siege. They burned them, and with the city besieged there was famine. -/
namespace Talmud.ZealotsBurnedTheStores
open Catalog

def words : List String := ["הוו", "בהו", "הנהו", "בריוני", "אמרו", "להו", "רבנן", "ניפוק", "ונעביד", "שלמא", "בהדייהו", "לא", "שבקינהו", "אמרו", "להו", "ניפוק", "ונעביד", "קרבא", "בהדייהו", "אמרו", "להו", "רבנן", "לא", "מסתייעא", "מילתא", "קמו", "קלנהו", "להנהו", "אמברי", "דחיטי", "ושערי", "והוה", "כפנא"]

abbrev sagesPropose (peace war : Bool) : Bool := peace && !war
abbrev famine (burnedStores siege : Bool) : Bool := burnedStores && siege

theorem textualCase (p : Bool) :
    ((words.drop 7).take 4 = ["ניפוק", "ונעביד", "שלמא", "בהדייהו"]) ∧
    (sagesPropose true false = true ∧ sagesPropose p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 25).take 8 = ["קמו", "קלנהו", "להנהו", "אמברי", "דחיטי", "ושערי", "והוה", "כפנא"]) ∧
    (famine true s = s ∧ famine false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ZealotsBurnedTheStores
