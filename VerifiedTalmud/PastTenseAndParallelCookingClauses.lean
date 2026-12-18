import VerifiedTalmud.Catalog
/-! 110a:1. The objection follows Rav Naḥman’s instruction at 109b:15. Contrast an untorn udder with the stomach of a suckling animal in its milk. Model roasting alone as in 109b:9, with permission before and after as the two coordinates. The answer attributes the wording to parallel construction. Compare that reading with the rejected inference that the past tense permits only a completed roast. Leave pot cooking outside the comparison. -/
namespace Talmud.PastTenseAndParallelCookingClauses
open Catalog

def words : List String := ["שבשלה", "בחלבה", "אסורה", "דאפילו", "דיעבד", "נמי", "לא", "תנא", "נמי", "רישא", "שבשלה"]

abbrev roast1638 (udder : Bool) := (udder,udder)
abbrev literal1638 (udder : Bool) := (false,udder)
def inPassage (p : Person) : Bool := [«rav-nachman-b-yaakov»].contains p

theorem textualCase (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["שבשלה", "בחלבה", "אסורה", "דאפילו", "דיעבד", "נמי", "לא"]) ∧
    ((roast1638 u).2 = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 4 = ["תנא", "נמי", "רישא", "שבשלה"]) ∧
    ((roast1638 u).2 = (literal1638 u).2 ∧ (roast1638 u ≠ literal1638 u ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PastTenseAndParallelCookingClauses
