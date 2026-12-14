import VerifiedTalmud.Catalog
/-! 22a:5. The flags record whether the heart holds an olive-bulk of blood and whether it was torn. A bird’s heart does not hold that measure. The same flags; an animal’s heart holds an olive-bulk. -/
namespace Talmud.HeartOfBirdAndBeast
open Catalog

def words : List String := ["תנן", "התם", "הלב", "קורעו", "ומוציא", "את", "דמו", "לא", "קרעו", "אינו", "עובר", "עליו", "א\"ר", "זירא", "אמר", "רב", "ל\"ש", "אלא", "בלב", "עוף", "הואיל", "ואין", "בו", "כזית", "אבל", "לב", "בהמה", "דיש", "בו", "כזית", "אסור", "וחייבין", "עליו", "כרת"]

abbrev liable (holdsOliveBulk torn : Bool) := holdsOliveBulk && !torn

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 13).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 14).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["לא", "קרעו", "אינו", "עובר", "עליו"]) ∧
    (liable false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 10 = ["אבל", "לב", "בהמה", "דיש", "בו", "כזית", "אסור", "וחייבין", "עליו", "כרת"]) ∧
    (liable true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HeartOfBirdAndBeast
