import VerifiedTalmud.Catalog
/-! 5b:9–10. The flags mark ben Azzai’s view and a path through the colonnade. The Rabbis hold him liable; ben Azzai exempts. Walking is like standing, so in the colonnade, a separate domain, he is as if he set the object down. -/
namespace Talmud.CarryingThroughAColonnade
open Catalog

def paragraph9 : List String := ["ת\"ר", "המוציא", "מחנות", "לפלטיא", "דרך", "סטיו", "חייב", "ובן", "עזאי", "פוטר"]
def paragraph10 : List String := ["בשלמא", "בן", "עזאי", "קסבר", "מהלך", "כעומד", "דמי", "אלא", "רבנן", "נהי", "נמי", "דקסברי", "מהלך", "לאו", "כעומד", "דמי", "היכא", "אשכחנא", "כה\"ג", "דחייב"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableForCarrying (benAzzaiView viaColonnade : Bool) := !(benAzzaiView && viaColonnade)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 7).take 2 = ["ובן", "עזאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 1).take 9 = ["המוציא", "מחנות", "לפלטיא", "דרך", "סטיו", "חייב", "ובן", "עזאי", "פוטר"]) ∧
    (liableForCarrying false s = true ∧ liableForCarrying true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 13).take 4 = ["קסבר", "מהלך", "כעומד", "דמי"]) ∧
    (liableForCarrying true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CarryingThroughAColonnade
