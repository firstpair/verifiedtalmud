import VerifiedTalmud.Catalog
/-! 68a:3–5. Model only the refusal condition in Abaye’s explanation. No actual request leaves the potential response undetermined. Hold the other conditions fixed. Failure of this particular test requires both a request and failure to supply. -/
namespace Talmud.AbayeSharedSupplies
open Catalog

def paragraph3 : List String := ["א\"ל", "רבה", "בר", "רב", "חנן", "לאביי", "מבואה", "דאית", "ביה", "תרי", "גברי", "רברבי", "כרבנן", "לא", "ליהוי", "ביה", "לא", "עירוב", "ולא", "שיתוף", "א\"ל", "מאי", "נעביד", "מר", "לאו", "אורחיה", "אנא", "טרידנא", "בגירסאי", "אינהו", "לא", "משגחי"]
def paragraph4 : List String := ["ואי", "אקני", "להו", "פיתא", "בסלא", "כיון", "דאי", "בעו", "לה", "מינאי", "ולא", "אפשר", "ליתבה", "נהלייהו", "בטיל", "שיתוף"]
def paragraph5 : List String := ["דתניא", "אחד", "מבני", "מבוי", "שביקש", "יין", "ושמן", "ולא", "נתנו", "לו", "בטל", "השיתוף"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev survives (requested supplied : Bool) := requested = true → supplied = true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 5 = ["ואי", "אקני", "להו", "פיתא", "בסלא"] ∧
     (words.drop 38).take 4 = ["דאי", "בעו", "לה", "מינאי"] ∧
     (words.drop 46).take 2 = ["בטיל", "שיתוף"]) ∧
    ((survives r true ∧ survives r false) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 52).take 8 = ["שביקש", "יין", "ושמן", "ולא", "נתנו", "לו", "בטל", "השיתוף"]) ∧
    (¬ survives r s ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.AbayeSharedSupplies
