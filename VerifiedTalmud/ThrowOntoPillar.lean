import VerifiedTalmud.Catalog
/-! 99b:2–3. The flags record a forbidden lifting and a forbidden placing. The other side of the question, passage through an exempt zone, is not modeled. Count one answer each for Rava, Rav Yosef and Abaye. -/
namespace Talmud.ThrowOntoPillar
open Catalog

def paragraph2 : List String := ["בעא", "מיניה", "רב", "מרדכי", "מרבא", "עמוד", "ברה\"ר", "גבוה", "י'", "ורחב", "ד'", "וזרק", "ונח", "על", "גביו", "מהו", "מי", "אמרינן", "הרי", "עקירה", "באיסור", "הרי", "הנחה", "באיסור", "או", "דילמא", "כיון", "דממקום", "פטור", "קאתיא", "לא"]
def paragraph3 : List String := ["א\"ל", "מתניתין", "היא", "אתא", "שייליה", "לרב", "יוסף", "א\"ל", "מתניתין", "היא", "אתא", "שייליה", "לאביי", "א\"ל", "מתני'", "היא", "אמר", "להו", "כולכו", "ברוקא", "דהדדי", "תפיתו"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (liftForbidden placeForbidden : Bool) := liftForbidden && placeForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 2).take 2 = ["רב", "מרדכי"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["מרבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 36).take 2 = ["לרב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["לאביי"]) else
  false

theorem textualCase (l p : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 6 = ["הרי", "עקירה", "באיסור", "הרי", "הנחה", "באיסור"]) ∧
    (liable l p = true ↔ l = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (r y a : Nat) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 49).take 4 = ["כולכו", "ברוקא", "דהדדי", "תפיתו"]) ∧
    (r = 1 → y = 1 → a = 1 → r + y + a = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThrowOntoPillar
