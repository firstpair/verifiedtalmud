import VerifiedTalmud.Catalog
/-! 146a:3. The flag says whether he ate. Collected. -/
namespace Talmud.BetrothalGiftsCollected
open Catalog

def words : List String := ["מתני׳", "השולח", "סבלונות", "לבית", "חמיו", "שלח", "שם", "מאה", "מנה", "ואכל", "שם", "סעודת", "חתן", "אפילו", "בדינר", "אינן", "נגבין", "לא", "אכל", "שם", "סעודת", "חתן", "הרי", "אלו", "נגבין", "שלח", "סבלונות", "מרובין", "שיחזרו", "עמה", "לבית", "בעלה", "הרי", "אלו", "נגבין", "סבלונות", "מועטין", "שתשתמש", "בהן", "בבית", "אביה", "אין", "נגבין:"]

abbrev collected4165 (feastEaten : Bool) : Bool := !feastEaten

theorem textualCase  :
    ((words.drop 9).take 8 = ["ואכל", "שם", "סעודת", "חתן", "אפילו", "בדינר", "אינן", "נגבין"]) ∧
    (collected4165 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["לא", "אכל", "שם", "סעודת", "חתן", "הרי", "אלו", "נגבין"]) ∧
    (collected4165 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalGiftsCollected
