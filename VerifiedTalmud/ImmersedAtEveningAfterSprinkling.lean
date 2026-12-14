import VerifiedTalmud.Catalog
/-! 14b:1–2. He serves all day, and toward evening they sprinkle on him and he immerses, so he is ready at sunset once both are done. The mishna lists burning the incense before tending the lamps (positions 1 and 2), which the Gemara then sets against the lottery order. -/
namespace Talmud.ImmersedAtEveningAfterSprinkling
open Catalog

def paragraph1 : List String := ["ראשי", "גבעולין", "ויזה", "אביי", "אמר", "אפילו", "תימא", "ר\"ע", "דעביד", "עבודה", "כוליה", "יומא", "ולפניא", "מדו", "עליה", "וטביל", "ועביד", "הערב", "השמש"]
def paragraph2 : List String := ["ומקטיר", "את", "הקטורת", "ומטיב", "את", "הנרות", "אלמא", "קטורת", "ברישא", "והדר", "נרות", "ורמינהו", "מי", "שזכה", "בדישון", "מזבח", "הפנימי", "ומי", "שזכה", "במנורה", "ומי", "שזכה", "בקטורת"]

def words : List String := paragraph1 ++ paragraph2
abbrev readyAtEvening (sprinkled immersed : Bool) := sprinkled && immersed
abbrev comesBefore (first second : Nat) : Bool := first < second

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 2 = ["אביי", "אמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 7).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 8 = ["דעביד", "עבודה", "כוליה", "יומא", "ולפניא", "מדו", "עליה", "וטביל"]) ∧
    (readyAtEvening true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 5 = ["אלמא", "קטורת", "ברישא", "והדר", "נרות"]) ∧
    (comesBefore 1 2 = true ∧ comesBefore 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersedAtEveningAfterSprinkling
