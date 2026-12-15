import VerifiedTalmud.Catalog
/-! 95b:3. Fix the class of offering and the opinion. Treat scouring and rinsing as the paired requirement. Restrict the model to these uses of the vessel and compare the two opinions. -/
namespace Talmud.ScouringAfterCookingOrPouring
open Catalog

def words : List String := ["מתני׳", "אחד", "שבישל", "בו", "ואחד", "שעירה", "לתוכה", "רותח", "אחד", "קדשי", "הקדשים", "ואחד", "קדשים", "קלים", "טעונין", "מריקה", "ושטיפה", "ר\"ש", "אומר", "קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה:"]

abbrev required (cooked poured lesser shimon : Bool) := (cooked || poured) && !(lesser && shimon)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 7 = ["אחד", "שבישל", "בו", "ואחד", "שעירה", "לתוכה", "רותח"] ∧
     (words.drop 14).take 3 = ["טעונין", "מריקה", "ושטיפה"]) ∧
    (required true false l s = required false true l s) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (c p l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 8 = ["ר\"ש", "אומר", "קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה:"]) ∧
    (required c p l false ≠ required c p l true ↔ (c = true ∨ p = true) ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> cases l <;> decide

end Talmud.ScouringAfterCookingOrPouring
