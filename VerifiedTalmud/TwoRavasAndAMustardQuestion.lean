import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:14. The guest takes his host’s question to Rava. Compare the exact prefixed words. Only the first occurrence continues with bar Rav Ḥanan. Keep the unnamed host outside the list of named stages. The first recipient lacks a ready answer. The guest then receives Rava’s reply about grain and legumes. -/
namespace Talmud.TwoRavasAndAMustardQuestion
open Catalog

def words : List String := ["אושפזיכניה", "דרבא", "בר", "רב", "חנן", "הוה", "ליה", "אסורייתא", "דחרדלא", "א\"ל", "מהו", "לפרוכי", "ומיכל", "מנייהו", "ביו\"ט", "לא", "הוה", "בידיה", "אתא", "לקמיה", "דרבא", "א\"ל", "מוללין", "מלילות", "ומפרכין", "קטניות", "ביו\"ט"]


def namesAt (n : Nat) := (words.drop n).take 1
def patronymic (start : Nat) := (words.drop start).take 3
def path : List Person := [«rava-b-rav-hanan-mustard»,«rava»]

def inPassage (p : Person) : Bool :=
  if p = «rava-b-rav-hanan-mustard» then decide ((words.drop 1).take 4 = ["דרבא", "בר", "רב", "חנן"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["לקמיה", "דרבא"]) else
  false

theorem nameCollision :
    (inPassage «rava-b-rav-hanan-mustard» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אושפזיכניה", "דרבא", "בר", "רב", "חנן"] ∧
     (words.drop 15).take 6 = ["לא", "הוה", "בידיה", "אתא", "לקמיה", "דרבא"]) ∧
    (namesAt 1 = namesAt 20 ∧ patronymic 2 = ["בר","רב","חנן"] ∧ patronymic 21 ≠ patronymic 2 ∧ path.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem recipientOfQuestion :
    (inPassage «rava-b-rav-hanan-mustard» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 12 = ["א\"ל", "מהו", "לפרוכי", "ומיכל", "מנייהו", "ביו\"ט", "לא", "הוה", "בידיה", "אתא", "לקמיה", "דרבא"] ∧
     (words.drop 24).take 3 = ["ומפרכין", "קטניות", "ביו\"ט"]) ∧
    (path.head? = some «rava-b-rav-hanan-mustard» ∧ path.getLast? = some «rava» ∧ path.head? ≠ path.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRavasAndAMustardQuestion
