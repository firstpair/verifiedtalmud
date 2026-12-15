import VerifiedTalmud.Catalog
/-! 39b:11. Assume the city is outside the owner’s ordinary limit and the owner has made no extension. Require the carriers to reach the destination and the owner’s limit to include the produce. -/
namespace Talmud.ProduceAndTheOwnersTravelLimit
open Catalog

def words : List String := ["מתני׳", "מי", "שהיו", "פירותיו", "בעיר", "אחרת", "וערבו", "בני", "אותה", "העיר", "להביא", "אצלו", "מפירותיו", "לא", "יביאו", "לו", "ואם", "ערב", "הוא", "פירותיו", "כמוהו"]

abbrev bring (residents owner : Bool) := residents && owner

theorem textualCase (r : Bool) :
    ((words.drop 6).take 10 = ["וערבו", "בני", "אותה", "העיר", "להביא", "אצלו", "מפירותיו", "לא", "יביאו", "לו"]) ∧
    (bring r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 16).take 5 = ["ואם", "ערב", "הוא", "פירותיו", "כמוהו"]) ∧
    (bring r true ≠ bring r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ProduceAndTheOwnersTravelLimit
