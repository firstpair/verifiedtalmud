import VerifiedTalmud.Catalog
/-! 63b:9–10. The function gives each sage’s verdict on one who sleeps in the couple’s room. Rava blesses him when the wife is a menstruant. The Gemara then rejects this. -/
namespace Talmud.SleepingWhereCoupleRests
open Catalog

def paragraph9 : List String := ["ואמר", "רב", "יוסף", "אפי'", "באשתו", "נדה"]
def paragraph10 : List String := ["רבא", "אמר", "אם", "אשתו", "נדה", "היא", "תבא", "עליו", "ברכה", "ולא", "היא", "דעד", "האידנא", "מאן", "נטריה"]

def words : List String := paragraph9 ++ paragraph10
abbrev blameworthy (wifeNidda : Bool) (p : Person) : Bool := if p = «rava» then !wifeNidda else true

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 6).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 2 = ["באשתו", "נדה"]) ∧
    (blameworthy n «rav-yosef-b-chiyya» = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["אם", "אשתו", "נדה", "היא", "תבא", "עליו", "ברכה"] ∧
     (words.drop 15).take 2 = ["ולא", "היא"]) ∧
    (blameworthy true «rava» = false ∧ blameworthy false «rava» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SleepingWhereCoupleRests
