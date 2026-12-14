import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47a:2–4. Add the three on the right and the two on the left. The model covers an extra lobe only: in the row of lobes it is permitted, between the rows it is not. Rav Aḥa, who sat at the door, is not linked. -/
namespace Talmud.FiveLobesOfTheLung
open Catalog

def paragraph2 : List String := ["ואמר", "רבא", "ה'", "אוני", "אית", "לה", "לריאה", "אפה", "כלפי", "גברא", "תלתא", "מימינא", "ותרתי", "משמאלא", "חסיר", "או", "יתיר", "או", "חליף", "טרפה"]
def paragraph3 : List String := ["ההוא", "יתירתא", "דאתאי", "לקמיה", "דמרימר", "הוה", "יתיב", "רב", "אחא", "אבבא", "א\"ל", "מאי", "אמר", "לך", "א\"ל", "אכשרה", "ניהלה", "א\"ל", "הדר", "עיילה", "קמיה", "א\"ל", "זיל", "אימא", "ליה", "למאן", "דיתיב", "אבבא", "לית", "הלכתא", "כוותיה", "דרבא", "ביתרת"]
def paragraph4 : List String := ["והני", "מילי", "דקיימא", "בדרא", "דאוני", "אבל", "ביני", "ביני", "טרפה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev tereifa (lobes : Nat) (extraInRow : Bool) : Bool := decide (lobes ≠ 5) && !extraInRow

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «mareimar» then decide ((words.drop 24).take 1 = ["דמרימר"]) else
  false

theorem textualCase (r l : Nat) :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 10).take 4 = ["תלתא", "מימינא", "ותרתי", "משמאלא"]) ∧
    (r = 3 → l = 2 → r + l = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 55).take 7 = ["דקיימא", "בדרא", "דאוני", "אבל", "ביני", "ביני", "טרפה"]) ∧
    (tereifa 6 true = false ∧ tereifa 6 false = true ∧ tereifa 5 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveLobesOfTheLung
