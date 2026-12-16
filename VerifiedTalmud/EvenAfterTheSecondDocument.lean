import VerifiedTalmud.Catalog
/-! 88b:17. Apply Rabbi Yosei ben Keifar’s distinction after fixing the Gemara’s requirement of a second bill of divorce. For betrothal alone the document still matters. The later union’s status determines whether return is permitted on this reading. A completed intervening marriage still bars it. -/
namespace Talmud.EvenAfterTheSecondDocument
open Catalog

def words : List String := ["לעולם", "בעיא", "גט", "אי", "הכי", "נמצא", "זה", "מחזיר", "גרושתו", "משנתארסה", "כר'", "יוסי", "בן", "כיפר", "דאמר", "מן", "הנשואין", "אסורה", "מן", "האירוסין", "מותרת"]

abbrev return323 (marriage document : Bool) := document && !marriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-kippar» then decide ((words.drop 11).take 3 = ["יוסי", "בן", "כיפר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 0).take 3 = ["לעולם", "בעיא", "גט"] ∧
     (words.drop 18).take 3 = ["מן", "האירוסין", "מותרת"]) ∧
    (return323 false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 15).take 6 = ["מן", "הנשואין", "אסורה", "מן", "האירוסין", "מותרת"]) ∧
    (return323 m true = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EvenAfterTheSecondDocument
