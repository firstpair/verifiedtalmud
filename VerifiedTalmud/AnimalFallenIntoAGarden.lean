import VerifiedTalmud.Catalog
/-! 57b:13–14. The first flag says the produce cushioned the fall, the second that the animal then ate from the garden. Rav limits the mishna to a cushioned fall. He pays nothing, not even for the benefit, because the eating was unusual after a fall; the Gemara compares Rav’s “it should not have eaten”. -/
namespace Talmud.AnimalFallenIntoAGarden
open Catalog

def paragraph13 : List String := ["נפלה", "לגינה", "ונהנית", "משלמת", "מה", "שנהנית:", "אמר", "רב", "בנחבטה"]
def paragraph14 : List String := ["אבל", "אכלה", "אפילו", "מה", "שנהנית", "אינה", "משלמת", "לימא", "רב", "לטעמיה", "דאמר", "רב", "היה", "לה", "שלא", "תאכל"]

def words : List String := paragraph13 ++ paragraph14
abbrev paysBenefit (cushioned ateAfter : Bool) : Bool := cushioned && !ateAfter

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "בנחבטה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 3 = ["אמר", "רב", "בנחבטה"]) ∧
    (paysBenefit true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 7 = ["אבל", "אכלה", "אפילו", "מה", "שנהנית", "אינה", "משלמת"]) ∧
    (paysBenefit c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AnimalFallenIntoAGarden
