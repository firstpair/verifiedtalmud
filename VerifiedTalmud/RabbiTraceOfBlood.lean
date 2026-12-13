import VerifiedTalmud.Catalog
/-! 51a:5. Formalize the rhetorical question as excluding blood in the absence of a wound. This checks the logic of the inference only. A negative observation is consistent with either wound status. The converse is not assumed. -/
namespace Talmud.RabbiTraceOfBlood
open Catalog

def words : List String := ["אמר", "ליה", "מפטיר", "כנסיות", "אנא", "לעילא", "מרבי", "רבה", "והוה", "רב", "הונא", "ציפוראה", "ורבי", "יוסי", "מדאה", "יושבין", "לפניו", "ובאת", "לפני", "רבי", "מחט", "שנמצאת", "בעובי", "בית", "הכוסות", "מצד", "אחד", "והפכה", "רבי", "ומצא", "עליה", "קורט", "דם", "וטרפה", "ואמר", "אם", "אין", "שם", "מכה", "קורט", "דם", "מנין", "אמר", "ליה", "טרח", "טרייה", "לההוא", "גברא", "מתניתין", "היא", "המסס", "ובית", "הכוסות", "שניקבו", "לחוץ:"]

abbrev inference (wound trace : Bool) := wound = false → trace = false

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 19).take 1 = ["רבי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 4 = ["ומצא", "עליה", "קורט", "דם"] ∧
     (words.drop 35).take 7 = ["אם", "אין", "שם", "מכה", "קורט", "דם", "מנין"]) ∧
    ((inference w true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 2 = ["והפכה", "רבי"] ∧
     (words.drop 35).take 7 = ["אם", "אין", "שם", "מכה", "קורט", "דם", "מנין"]) ∧
    ((inference true t ∧ inference false t) ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RabbiTraceOfBlood
