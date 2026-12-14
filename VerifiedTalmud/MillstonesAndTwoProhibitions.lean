import VerifiedTalmud.Catalog
/-! 113a:10–11. The flags record that the item is a millstone and that it is a widow’s garment. He violates one by entering the house and one by taking a millstone. The flags record each. -/
namespace Talmud.MillstonesAndTwoProhibitions
open Catalog

def paragraph10 : List String := ["מתיב", "רב", "יוסף", "(דברים", "כד,", "ו)", "לא", "יחבל", "ריחים", "ורכב", "הא", "דברים", "אחרים", "חבל", "(דברים", "כד,", "יז)", "לא", "תחבל", "בגד", "אלמנה", "הא", "של", "אחרים", "תחבל", "מאן", "אי", "נימא", "בעל", "חוב", "הא", "כתיב", "(דברים", "כד,", "י)", "לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו", "אלא", "לאו", "שליח", "ב\"ד"]
def paragraph11 : List String := ["תרגמה", "רב", "פפא", "בריה", "דרב", "נחמן", "קמיה", "דרב", "יוסף", "ואמרי", "לה", "רב", "פפא", "בריה", "דרב", "יוסף", "קמיה", "דרב", "יוסף", "לעולם", "בבעל", "חוב", "ולעבור", "עליו", "בשני", "לאוין"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayTake (millstone widowsGarment : Bool) := !millstone && !widowsGarment
abbrev prohibitions (entered millstone : Bool) : Nat := (if entered then 1 else 0) + (if millstone then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 8 = ["לא", "יחבל", "ריחים", "ורכב", "הא", "דברים", "אחרים", "חבל"]) ∧
    (mayTake m w = true ↔ m = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (e m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 64).take 7 = ["לעולם", "בבעל", "חוב", "ולעבור", "עליו", "בשני", "לאוין"]) ∧
    (prohibitions e m = 2 ↔ e = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

end Talmud.MillstonesAndTwoProhibitions
