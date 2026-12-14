import VerifiedTalmud.Catalog
/-! 12a:12–13. The flags mark a slave able to walk, one who is bound, and one standing still. On Rava’s rule what cannot acquire while walking cannot acquire while standing or sitting. The halakha is that a bound slave, who cannot walk, acquires like a fixed courtyard. -/
namespace Talmud.BoundSlaveAsACourtyard
open Catalog

def paragraph12 : List String := ["וכי", "עודן", "עליו", "מאי", "הוי", "חצר", "מהלכת", "היא", "וחצר", "מהלכת", "לא", "קנה", "וכי", "תימא", "בעומד", "והא", "אמר", "רבא", "כל", "שאילו", "מהלך", "לא", "קנה", "עומד", "ויושב", "לא", "קנה"]
def paragraph13 : List String := ["והלכתא", "בכפות"]

def words : List String := paragraph12 ++ paragraph13
abbrev acquires (mobile bound standing : Bool) : Bool := bound || !mobile

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 9 = ["כל", "שאילו", "מהלך", "לא", "קנה", "עומד", "ויושב", "לא", "קנה"]) ∧
    (acquires true false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 2 = ["והלכתא", "בכפות"]) ∧
    (acquires m true s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.BoundSlaveAsACourtyard
