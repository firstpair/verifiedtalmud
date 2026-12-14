import VerifiedTalmud.Catalog
/-! 14a:18–19. The numbers are handbreadths. A circumference of three gives a width of one; the Sea’s thirty gives ten. The numbers are cubits. The Sea measured ten from rim to rim and a line of thirty went around it, so the circumference is three times the width. -/
namespace Talmud.SeaOfTenCubitsAndThirtyAround
open Catalog

def paragraph18 : List String := ["עגולה", "רואין", "אותה", "כאילו", "היא", "מרובעת:", "הא", "תו", "למה", "לי", "סיפא", "איצטריכא", "ליה", "כל", "שיש", "בהיקיפו", "ג'", "טפחים", "יש", "בו", "רחב", "טפח"]
def paragraph19 : List String := ["מנא", "הני", "מילי", "א\"ר", "יוחנן", "אמר", "קרא", "(מלכים", "א", "ז,", "כג)", "ויעש", "את", "הים", "מוצק", "עשר", "באמה", "משפתו", "עד", "שפתו", "עגול", "סביב", "וחמש", "באמה", "קומתו", "וקו", "שלשים", "באמה", "יסוב", "אותו", "סביב"]

def words : List String := paragraph18 ++ paragraph19
abbrev widthFromCircumference (c : Nat) : Nat := c / 3
abbrev circumference (diameter : Nat) : Nat := 3 * diameter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 3 = ["יוחנן", "אמר", "קרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 4 = ["יש", "בו", "רחב", "טפח"]) ∧
    (widthFromCircumference 3 = 1 ∧ widthFromCircumference 30 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 5 = ["עשר", "באמה", "משפתו", "עד", "שפתו"]) ∧
    (circumference 10 = 30 ∧ circumference 1 = 3 ∧ widthFromCircumference (circumference 10) = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeaOfTenCubitsAndThirtyAround
