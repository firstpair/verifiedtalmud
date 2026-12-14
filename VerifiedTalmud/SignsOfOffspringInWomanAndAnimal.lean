import VerifiedTalmud.Catalog
/-! 25a:12–13. Code 0 is agreed not to be offspring, code 1 disputed; in this version the dispute is over cloudy fluid, and clear fluid is agreed not to be offspring. Rav Naḥman, cited by abbreviation, is not linked. For a small animal a discharge, for a large one a placenta, for a woman a sac and a placenta: two signs for a woman, one for an animal. -/
namespace Talmud.SignsOfOffspringInWomanAndAnimal
open Catalog

def paragraph12 : List String := ["וכן", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "מחלוקת", "בעכור", "אבל", "בצלול", "דברי", "הכל", "אינו", "ולד"]
def paragraph13 : List String := ["איתיביה", "רבא", "לר\"נ", "אלא", "אמרו", "סימן", "ולד", "בבהמה", "דקה", "טינוף", "בגסה", "שליא", "באשה", "שפיר", "ושליא"]

def words : List String := paragraph12 ++ paragraph13
def status (clearFluid nahmanVersion : Bool) : Nat := if clearFluid && nahmanVersion then 0 else 1
def signsOfOffspring (isWoman isLarge : Bool) : Nat := if isWoman then 2 else if isLarge then 1 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["רבא", "לר\"נ"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["מחלוקת", "בעכור", "אבל", "בצלול", "דברי", "הכל", "אינו", "ולד"]) ∧
    (status true true = 0 ∧ status false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 10 = ["סימן", "ולד", "בבהמה", "דקה", "טינוף", "בגסה", "שליא", "באשה", "שפיר", "ושליא"]) ∧
    (signsOfOffspring true false = 2 ∧ signsOfOffspring false true = 1 ∧ signsOfOffspring false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsOfOffspringInWomanAndAnimal
