import VerifiedTalmud.Catalog
/-! 105b:5. The flags record the direction of the eyes and of the heart. This compares the second opinion in the preceding dispute with the father’s rule. -/
namespace Talmud.EyesDownHeartUp
open Catalog

def words : List String := ["וחד", "אמר", "עיניו", "למעלה", "שנאמר", "(איכה", "ג,", "מא)", "נשא", "לבבנו", "אל", "כפים", "אדהכי", "אתא", "ר'", "ישמעאל", "בר'", "יוסי", "לגבייהו", "אמר", "להו", "במאי", "עסקיתו", "אמרו", "ליה", "בתפלה", "אמר", "להו", "כך", "אמר", "אבא", "המתפלל", "צריך", "שיתן", "עיניו", "למטה", "ולבו", "למעלה", "כדי", "שיתקיימו", "שני", "מקראות", "הללו"]

abbrev fulfils (eyesDown heartUp : Bool) := eyesDown && heartUp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 15).take 3 = ["ישמעאל", "בר'", "יוסי"]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 31).take 7 = ["המתפלל", "צריך", "שיתן", "עיניו", "למטה", "ולבו", "למעלה"]) ∧
    (fulfils e h = true ↔ e = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 0).take 4 = ["וחד", "אמר", "עיניו", "למעלה"]) ∧
    (fulfils false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EyesDownHeartUp
