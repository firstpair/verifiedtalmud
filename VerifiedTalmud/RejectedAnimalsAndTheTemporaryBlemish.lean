import VerifiedTalmud.Catalog
/-! 64a:7–9. The first flag marks Rav’s view, the second an animal with a temporary blemish. Rav learns from the temporary blemish that a rejected living animal may return. The flags are as before. Only the temporary blemish returns; every other rejected animal stays rejected. -/
namespace Talmud.RejectedAnimalsAndTheTemporaryBlemish
open Catalog

def paragraph7 : List String := ["אלא", "היינו", "טעמא", "דרב", "דיליף", "מבעל", "מום", "עובר", "בעל", "מום", "עובר", "לאו", "אע\"ג", "דלא", "חזי", "השתא", "כי", "הדר", "מיחזי", "שפיר", "דמי", "הכא", "נמי", "לא", "שנא"]
def paragraph8 : List String := ["והתם", "מנא", "לן", "דכתיב", "(ויקרא", "כב,", "כה)", "כי", "משחתם", "בהם", "מום", "בם", "מום", "בם", "הוא", "דלא", "ירצו", "הא", "עבר", "מומן", "ירצו"]
def paragraph9 : List String := ["ור'", "יוחנן", "מיעט", "רחמנא", "בהם", "הם", "הוא", "דכי", "עבר", "מומן", "ירצו", "הא", "כל", "דחויין", "הואיל", "ונדחו", "נדחו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev acceptableAfterRejection (rav temporaryBlemish : Bool) : Bool := rav || temporaryBlemish

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 7 = ["היינו", "טעמא", "דרב", "דיליף", "מבעל", "מום", "עובר"]) ∧
    (acceptableAfterRejection true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 6 = ["הא", "כל", "דחויין", "הואיל", "ונדחו", "נדחו"]) ∧
    (acceptableAfterRejection false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RejectedAnimalsAndTheTemporaryBlemish
