import VerifiedTalmud.Catalog
/-! 21a:8. The first flag marks the hours when eating leaven is still permitted; the second marks its time having passed, after which even benefit is forbidden. Methods: 0 burning, 1 crumbling and scattering to the wind, 2 casting into the sea. Rabbi Yehuda accepts only burning; the Sages accept all three. -/
namespace Talmud.FeedingLeavenAndHowToRemoveIt
open Catalog

def words : List String := ["מתני׳", "כל", "שעה", "שמותר", "לאכול", "מאכיל", "לבהמה", "לחיה", "ולעופות", "ומוכר", "לנכרי", "ומותר", "בהנאתו", "עבר", "זמנו", "אסור", "בהנאתו", "ולא", "יסיק", "בו", "תנור", "וכירים", "ר'", "יהודה", "אומר", "אין", "ביעור", "חמץ", "אלא", "שריפה", "וחכמים", "אומרים", "אף", "מפרר", "וזורה", "לרוח", "או", "מטיל", "לים:"]

abbrev mayFeed (eatingPermitted timePassed : Bool) : Bool := eatingPermitted && !timePassed
abbrev validRemoval (yehuda : Bool) (method : Nat) : Bool := method == 0 || (!yehuda && decide (method ≤ 2))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 4 = ["יהודה", "אומר", "אין", "ביעור"]) else
  false

theorem textualCase (e p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["כל", "שעה", "שמותר", "לאכול", "מאכיל", "לבהמה", "לחיה", "ולעופות"]) ∧
    (mayFeed e p = true ↔ (e = true ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 11 = ["אין", "ביעור", "חמץ", "אלא", "שריפה", "וחכמים", "אומרים", "אף", "מפרר", "וזורה", "לרוח"]) ∧
    (validRemoval true 0 = true ∧ validRemoval true 1 = false ∧ validRemoval false 1 = true ∧ validRemoval false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeedingLeavenAndHowToRemoveIt
