import VerifiedTalmud.Catalog
/-! 24a:13–14. Rav Ashi limits Rava’s statement to the case where it was said. The first flag records a refutation and the second an explicit statement. This follows the reading that Rav Pappa’s reply dismisses the question. Rav Kahana and Rav Mari, who ask the questions, are not modeled. -/
namespace Talmud.ShmuelRulingWhereStated
open Catalog

def paragraph13 : List String := ["א\"ל", "רב", "כהנא", "לרב", "אשי", "התם", "אמר", "רבא", "אע\"ג", "דתיובתא", "דשמואל", "הלכתא", "כוותיה", "דשמואל", "הכא", "מאי", "אמר", "ליה", "אטו", "כולהו", "בחדא", "מחתא", "מחתינהו", "אלא", "היכא", "דאיתמר", "איתמר", "והיכא", "דלא", "איתמר", "לא", "איתמר"]
def paragraph14 : List String := ["א\"ל", "רב", "מרי", "לרב", "פפא", "שער", "יוצא", "בבגדו", "מהו", "קרא", "עליה", "שער", "שער:"]

def words : List String := paragraph13 ++ paragraph14
abbrev follows (_refuted stated : Bool) := stated
abbrev concern (exposed throughGarment : Bool) := exposed && !throughGarment

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  if p = «rava» then decide ((words.drop 7).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["דשמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 36).take 1 = ["פפא"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 9).take 5 = ["דתיובתא", "דשמואל", "הלכתא", "כוותיה", "דשמואל"] ∧
     (words.drop 24).take 8 = ["היכא", "דאיתמר", "איתמר", "והיכא", "דלא", "איתמר", "לא", "איתמר"]) ∧
    (follows r s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 37).take 4 = ["שער", "יוצא", "בבגדו", "מהו"] ∧
     (words.drop 43).take 2 = ["שער", "שער:"]) ∧
    (concern true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShmuelRulingWhereStated
