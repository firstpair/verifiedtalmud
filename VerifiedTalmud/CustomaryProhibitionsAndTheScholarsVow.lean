import VerifiedTalmud.Catalog
/-! 81b:9. The flags mark that others customarily forbid the matter and that a sage dissolved it. One may not treat it as permitted merely to abolish the custom; it needs dissolution like a vow. The flags mark that the man is a Torah scholar and that the vow is his own. A scholar may not dissolve his own vows. The tanna is identified as ר"ג, an abbreviation (presumably Rabban Gamliel) left unnamed. -/
namespace Talmud.CustomaryProhibitionsAndTheScholarsVow
open Catalog

def words : List String := ["מאן", "תנא", "הא", "דתניא", "דברים", "המותרים", "ואחרים", "נהגו", "בהן", "איסור", "אי", "אתה", "רשאי", "לנהוג", "בהם", "היתר", "כדי", "לבטלן", "משום", "שנאמר", "לא", "יחל", "דברו", "דבר", "אחר", "לא", "יחל", "דברו", "מכאן", "לתלמיד", "חכם", "שאין", "מפר", "נדרי", "עצמו", "מני", "ר\"ג", "היא"]

abbrev mayTreatAsPermitted (othersForbid annulledByScholar : Bool) : Bool := !othersForbid || annulledByScholar
abbrev annulsOwnVow (scholar ownVow : Bool) : Bool := !(scholar && ownVow)

theorem textualCase (o a : Bool) :
    ((words.drop 10).take 8 = ["אי", "אתה", "רשאי", "לנהוג", "בהם", "היתר", "כדי", "לבטלן"]) ∧
    (mayTreatAsPermitted o a = false ↔ o = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (s o : Bool) :
    ((words.drop 28).take 7 = ["מכאן", "לתלמיד", "חכם", "שאין", "מפר", "נדרי", "עצמו"]) ∧
    (annulsOwnVow s o = false ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.CustomaryProhibitionsAndTheScholarsVow
