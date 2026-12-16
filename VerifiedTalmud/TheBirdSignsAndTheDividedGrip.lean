import VerifiedTalmud.Catalog
/-! 59a:6. The first field records predation. The second requires all three positive features. No priority for conflicting observations is inferred. The divided grip is recorded separately. Both numbered namesakes occur in the index for this page and the text does not distinguish them. -/
namespace Talmud.TheBirdSignsAndTheDividedGrip
open Catalog

def words : List String := ["מתני׳", "סימני", "בהמה", "וחיה", "נאמרו", "מן", "התורה", "וסימני", "העוף", "לא", "נאמרו", "אבל", "אמרו", "חכמים", "כל", "עוף", "הדורס", "טמא", "כל", "שיש", "לו", "אצבע", "יתירה", "וזפק", "וקורקבנו", "נקלף", "טהור", "ר'", "אלעזר", "בר'", "צדוק", "אומר", "כל", "עוף", "החולק", "את", "רגליו", "טמא"]

abbrev signs402 (claws digit crop peels split : Bool) := (claws, digit && crop && peels, split)

theorem textualCase (c d r p s : Bool) :
    ((words.drop 14).take 4 = ["כל", "עוף", "הדורס", "טמא"] ∧
     (words.drop 18).take 9 = ["כל", "שיש", "לו", "אצבע", "יתירה", "וזפק", "וקורקבנו", "נקלף", "טהור"]) ∧
    ((signs402 c d r p s).2.1 = true ↔ d = true ∧ r = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> cases r <;> cases p <;> cases s <;> decide

theorem consequence (d r p s : Bool) :
    ((words.drop 27).take 11 = ["ר'", "אלעזר", "בר'", "צדוק", "אומר", "כל", "עוף", "החולק", "את", "רגליו", "טמא"]) ∧
    ((signs402 false d r p s).2.2 = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> cases p <;> cases s <;> decide

end Talmud.TheBirdSignsAndTheDividedGrip
