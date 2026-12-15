import VerifiedTalmud.Catalog
/-! 21b:3–4. From the sixth hour on, leaven is forbidden by rabbinic law and worth nothing, so betrothal with it is disregarded at any hour from six; the hours are counted from daybreak. The first flag marks that burning is the mitzva, the second that benefit from leaven is forbidden; since benefit stays forbidden, one may not heat an oven with it even while burning it. -/
namespace Talmud.BetrothalWithLeaven
open Catalog

def paragraph3 : List String := ["עבר", "זמנו", "אסור", "בהנאתו:", "פשיטא", "לא", "צריכא", "לשעות", "דרבנן", "דאמר", "רב", "גידל", "אמר", "רב", "חייא", "בר", "יוסף", "א\"ר", "יוחנן", "המקדש", "משש", "שעות", "ולמעלה", "אפילו", "בחיטי", "קורדניתא", "אין", "חוששין", "לקדושין:"]
def paragraph4 : List String := ["ולא", "יסיק", "בו", "תנור", "וכירים:", "פשיטא", "לא", "צריכא", "לר'", "יהודה", "דאמר", "אין", "ביעור", "חמץ", "אלא", "שריפה", "סלקא", "דעתך", "אמינא", "הואיל", "ואמר", "ר'", "יהודה", "מצותו", "בשריפה", "בהדי", "דקא", "שריף", "ליה", "ליתהני", "מיניה", "קמ\"ל:"]

def words : List String := paragraph3 ++ paragraph4
abbrev betrothalValid (hour : Nat) := decide (hour < 6)
abbrev mayBenefitWhileBurning (burningIsMitzva benefitBanned : Bool) := burningIsMitzva && !benefitBanned

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 9).take 3 = ["דאמר", "רב", "גידל"]) else
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 13).take 4 = ["רב", "חייא", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 2 = ["לר'", "יהודה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 4 = ["המקדש", "משש", "שעות", "ולמעלה"]) ∧
    (6 ≤ h → betrothalValid h = false) := by
  refine ⟨by decide, ?_⟩
  intro hh; unfold betrothalValid; exact decide_eq_false (by omega)

theorem consequence (b : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 6 = ["בהדי", "דקא", "שריף", "ליה", "ליתהני", "מיניה"]) ∧
    (mayBenefitWhileBurning b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BetrothalWithLeaven
