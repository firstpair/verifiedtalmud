import VerifiedTalmud.Catalog
/-! 68a:7. Compare the last three words of the sages’ reply. The earlier word for whole stone is not taken as a direct mention of Solomon. Fix the reported precedent with the ephod stones. Whether the same means applies to the building is a separate premise. -/
namespace Talmud.TheShamirAndTheStonesOfTheEphod
open Catalog

def words : List String := ["אמר", "מר", "הכא", "תרגימו", "שידא", "ושידתין", "שידה", "ושידתין", "למאי", "איבעי", "ליה", "דכתיב", "(מלכים", "א", "ו,", "ז)", "והבית", "בהבנותו", "אבן", "שלמה", "מסע", "נבנה", "וגו'", "אמר", "להו", "לרבנן", "היכי", "אעביד", "אמרו", "ליה", "איכא", "שמירא", "דאייתי", "משה", "לאבני", "אפוד"]

abbrev precedent (usedBefore applicable : Bool) := usedBefore && applicable

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 33).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 16).take 6 = ["והבית", "בהבנותו", "אבן", "שלמה", "מסע", "נבנה"] ∧
     (words.drop 30).take 6 = ["איכא", "שמירא", "דאייתי", "משה", "לאבני", "אפוד"]) ∧
    (words.reverse.take 3 = ["אפוד","לאבני","משה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 26).take 2 = ["היכי", "אעביד"] ∧
     (words.drop 30).take 6 = ["איכא", "שמירא", "דאייתי", "משה", "לאבני", "אפוד"]) ∧
    (precedent true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheShamirAndTheStonesOfTheEphod
