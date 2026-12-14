import VerifiedTalmud.Catalog
/-! 6b:1–3. A substance covering most of the body that the person minds; flags: covers the majority, he minds it. The other two cases are themselves a decree, and one does not add a decree to a decree. -/
namespace Talmud.InterpositionDecreeUponDecree
open Catalog

def paragraph1 : List String := ["דבר", "תורה", "רובו", "ומקפיד", "עליו", "חוצץ", "ושאינו", "מקפיד", "עליו", "אינו", "חוצץ", "וגזרו", "על", "רובו", "שאינו", "מקפיד", "משום", "רובו", "המקפיד", "ועל", "מיעוטו", "המקפיד", "משום", "רובו", "המקפיד"]
def paragraph2 : List String := ["וליגזר", "נמי", "על", "מיעוטו", "שאינו", "מקפיד", "משום", "מיעוטו", "המקפיד", "אי", "נמי", "משום", "רובו", "שאינו", "מקפיד"]
def paragraph3 : List String := ["היא", "גופא", "גזירה", "ואנן", "ניקום", "ונגזר", "גזירה", "לגזירה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev torahInterposes (majority particular : Bool) : Bool := majority && particular
abbrev decreed (majority particular : Bool) : Bool := majority || particular

theorem textualCase (p : Bool) :
    ((words.drop 0).take 6 = ["דבר", "תורה", "רובו", "ומקפיד", "עליו", "חוצץ"]) ∧
    (torahInterposes true p = p ∧ torahInterposes false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    ((words.drop 43).take 5 = ["ואנן", "ניקום", "ונגזר", "גזירה", "לגזירה"]) ∧
    (decreed false false = false ∧ decreed m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.InterpositionDecreeUponDecree
