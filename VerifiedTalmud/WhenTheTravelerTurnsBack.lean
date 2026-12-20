import VerifiedTalmud.Catalog
/-! 33a:2. The traveler was unknown at the time of the vow. Compare later verification with the need for clarity at the outset raised on the next preserved side, 34a. The prediction itself must also be true. Both events prevent the proposed later test even if the condition happened to be true. This models the lenient treatment of the unresolved case, without concluding the prediction was false. -/
namespace Talmud.WhenTheTravelerTurnsBack
open Catalog

def words : List String := ["הרתיע", "לאחוריו", "אינו", "נזיר", "כו':", "טעמא", "משום", "דהרתיע", "לאחוריו", "הא", "אתי", "לקמן", "הוי", "נזיר", "מני"]
def context34ap1 : List String := ["אילימא", "ר'", "טרפון", "מי", "הוי", "נזיר", "כיון", "דבשעתא", "דקא", "נזר", "לא", "ידע", "אי", "פלוני", "הוא", "ואי", "לא", "מי", "חלה", "עליה", "נזירות", "והתניא", "ר'", "יהודה", "אומר", "משום", "ר'", "טרפון", "אין", "אחד", "מהן", "נזיר", "לפי", "שלא", "נתנה", "נזירות", "אלא", "להפלאה"]
def context34ap2 : List String := ["אלא", "ר\"י", "דכרי", "הוא", "דתניא", "הריני", "נזיר", "על", "מנת", "שיהא", "בכרי", "הזה", "מאה", "כור", "והלך", "ומצאו", "שנגנב", "או", "שאבד", "ר\"ש", "אוסר", "ור'", "יהודה", "מתיר"]


def later (identified truePrediction : Bool) := identified && truePrediction
def early (initiallyKnown truePrediction : Bool) := initiallyKnown && truePrediction

theorem direction (seen correct : Bool) :
    ((context34ap1.drop 28).take 10 = ["אין", "אחד", "מהן", "נזיר", "לפי", "שלא", "נתנה", "נזירות", "אלא", "להפלאה"] ∧
     (words.drop 5).take 9 = ["טעמא", "משום", "דהרתיע", "לאחוריו", "הא", "אתי", "לקמן", "הוי", "נזיר"]) ∧
    (later seen correct ≠ early false correct ↔ seen = true ∧ correct = true) := by
  refine ⟨by decide, ?_⟩
  cases seen <;> cases correct <;> decide

theorem lostEvidence (t : Bool) :
    ((context34ap2.drop 14).take 5 = ["והלך", "ומצאו", "שנגנב", "או", "שאבד"] ∧
     (words.drop 0).take 5 = ["הרתיע", "לאחוריו", "אינו", "נזיר", "כו':"]) ∧
    (later false t = false ∧ (later false t ≠ later true t ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhenTheTravelerTurnsBack
