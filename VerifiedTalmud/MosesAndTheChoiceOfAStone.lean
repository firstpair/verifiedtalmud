import VerifiedTalmud.Catalog
/-! 11a:8. Model the force of the rhetorical question by requiring a genuine choice. Given the stone, either alternative is sufficient for a contrast. Changing the availability of a cushion matters only if the pillow is unavailable. No rule using only whether the stone was chosen can determine whether a comfortable alternative was declined. The question about available comforts adds a premise to the argument from Moses’s example. -/
namespace Talmud.MosesAndTheChoiceOfAStone
open Catalog

def words : List String := ["אלא", "יצער", "אדם", "עם", "הצבור", "שכן", "מצינו", "במשה", "רבינו", "שציער", "עצמו", "עם", "הצבור", "שנאמר", "(שמות", "יז,", "יב)", "וידי", "משה", "כבדים", "ויקחו", "אבן", "וישימו", "תחתיו", "וישב", "עליה", "וכי", "לא", "היה", "לו", "למשה", "כר", "אחת", "או", "כסת", "אחת", "לישב", "עליה", "אלא", "כך", "אמר", "משה", "הואיל", "וישראל", "שרויין", "בצער", "אף", "אני", "אהיה", "עמהם", "בצער", "וכל", "המצער", "עצמו", "עם", "הצבור", "זוכה", "ורואה", "בנחמת", "צבור"]

def evidence (available declined : Bool) := available && declined

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 2 = ["במשה", "רבינו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 20).take 6 = ["ויקחו", "אבן", "וישימו", "תחתיו", "וישב", "עליה"] ∧
     (words.drop 26).take 12 = ["וכי", "לא", "היה", "לו", "למשה", "כר", "אחת", "או", "כסת", "אחת", "לישב", "עליה"]) ∧
    (evidence (p || true) true ≠ evidence (p || false) true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 5).take 8 = ["שכן", "מצינו", "במשה", "רבינו", "שציער", "עצמו", "עם", "הצבור"] ∧
     (words.drop 42).take 9 = ["הואיל", "וישראל", "שרויין", "בצער", "אף", "אני", "אהיה", "עמהם", "בצער"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a d, f d = evidence a d) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h false true).symm.trans (h true true); contradiction

end Talmud.MosesAndTheChoiceOfAStone
