import VerifiedTalmud.Catalog
import VerifiedTalmud.RabbiDetachedSinewsDescend
/-! 90b:1. Continue Rabbi Yehuda HaNasi’s response from 90a:18. Among the attached cases the permitted sinews need no special inclusion, whereas the sciatic nerve does. Use the preceding rule for Rabbi from 90a:16. This inclusion concerns an attached nerve and supplies no detached case. -/
namespace Talmud.TheAttachedNerveAndTheInclusiveVerse
open Catalog

def words : List String := ["לא", "איצטריך", "קרא", "לרבויי", "כי", "איצטריך", "קרא", "לגיד", "הנשה", "במחובר"]

abbrev inclusion1635 (attached nerve : Bool) := attached && nerve
abbrev ascends1635 := Talmud.RabbiDetachedSinewsDescend.ascends
def inPassage (p : Person) : Bool := [«rabi»].contains p

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["לא", "איצטריך", "קרא", "לרבויי"] ∧
     (words.drop 4).take 6 = ["כי", "איצטריך", "קרא", "לגיד", "הנשה", "במחובר"]) ∧
    (inclusion1635 a true ≠ inclusion1635 a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a n : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 6 = ["כי", "איצטריך", "קרא", "לגיד", "הנשה", "במחובר"]) ∧
    (inclusion1635 a n = true → ascends1635 a true = true ∧ ascends1635 (!a) true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

end Talmud.TheAttachedNerveAndTheInclusiveVerse
