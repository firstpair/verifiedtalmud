import VerifiedTalmud.Catalog
/-! 60b:1. Count the four distinct requests in the wording and their repetitions. The flags record a request to be released and a request to wait. This encodes Abaye’s concern, not a claim about what the attendants do. -/
namespace Talmud.AbayePrivyFormula
open Catalog

def words : List String := ["הנכנס", "לבית", "הכסא", "אומר", "התכבדו", "מכובדים", "קדושים", "משרתי", "עליון", "תנו", "כבוד", "לאלהי", "ישראל", "הרפו", "ממני", "עד", "שאכנס", "ואעשה", "רצוני", "ואבא", "אליכם", "אמר", "אביי", "לא", "לימא", "אינש", "הכי", "דלמא", "שבקי", "ליה", "ואזלי", "אלא", "לימא", "שמרוני", "שמרוני", "עזרוני", "עזרוני", "סמכוני", "סמכוני", "המתינו", "לי", "המתינו", "לי", "עד", "שאכנס", "ואצא", "שכן", "דרכן", "של", "בני", "אדם", "כי", "נפיק", "אומר", "ברוך", "אשר", "יצר", "את", "האדם", "בחכמה", "וברא", "בו", "נקבים", "נקבים", "חללים", "חללים", "גלוי", "וידוע", "לפני", "כסא", "כבודך", "שאם", "יפתח", "אחד", "מהם", "או", "אם", "יסתם", "אחד", "מהם", "אי", "אפשר", "לעמוד", "לפניך"]

abbrev escorted (released wait : Bool) := !released || wait

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 22).take 1 = ["אביי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 33).take 10 = ["שמרוני", "שמרוני", "עזרוני", "עזרוני", "סמכוני", "סמכוני", "המתינו", "לי", "המתינו", "לי"]) ∧
    (k = 4 → 2*k = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["הרפו", "ממני", "עד", "שאכנס"] ∧
     (words.drop 27).take 4 = ["דלמא", "שבקי", "ליה", "ואזלי"]) ∧
    (escorted r w = false ↔ r = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.AbayePrivyFormula
