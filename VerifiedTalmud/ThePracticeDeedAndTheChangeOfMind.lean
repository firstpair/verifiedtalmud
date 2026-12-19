import VerifiedTalmud.Catalog
/-! 24b:3. Rav Pappa identifies the first as practice. The second was meant for divorce but a different couple. Test whether matching the intended parties can affect an exercise document. Rav Ashi takes the instructional verb to support practice writing. Even if names match, an exercise fails the purpose test independently of later reconsideration. -/
namespace Talmud.ThePracticeDeedAndTheChangeOfMind
open Catalog

def words : List String := ["גמ׳", "כתב", "לגרש", "את", "אשתו", "ונמלך", "וכו'", "ואלא", "רישא", "במאי"]

def context24bp4 : List String := ["אמר", "רב", "פפא", "בסופרין", "העשויין", "להתלמד", "עסקינן", "אמר", "רב", "אשי", "דיקא", "נמי", "דקתני", "סופרין", "מקרין", "ולא", "קתני", "סופרין", "קוראין", "ש\"מ"]
def usable (meantForDivorce forThisCouple : Bool) := meantForDivorce && forThisCouple
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context24bp4.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-ashi» then decide ((context24bp4.drop 7).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (rightParties : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 6 = ["כתב", "לגרש", "את", "אשתו", "ונמלך", "וכו'"] ∧
     (words.drop 7).take 3 = ["ואלא", "רישא", "במאי"]) ∧
    (((context24bp4.drop 3).take 4 = ["בסופרין", "העשויין", "להתלמד", "עסקינן"]) ∧ (usable false rightParties = usable true false ∧ (usable true rightParties ≠ usable false rightParties ↔ rightParties = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases rightParties <;> decide

theorem consequence (purpose : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 3 = ["ואלא", "רישא", "במאי"]) ∧
    (((context24bp4.drop 13).take 6 = ["סופרין", "מקרין", "ולא", "קתני", "סופרין", "קוראין"]) ∧ (usable purpose true ≠ usable purpose false ↔ purpose = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases purpose <;> decide

end Talmud.ThePracticeDeedAndTheChangeOfMind
