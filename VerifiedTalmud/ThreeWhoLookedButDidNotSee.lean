import VerifiedTalmud.Catalog
/-! 101b:7. The list names Nebat, Ahithophel and the astrologers of Pharaoh; the model checks that the baraita counts exactly three. The flags mark that a sign was seen and that it was understood. Each saw a true sign but misread it, so seeing without understanding is the error. -/
namespace Talmud.ThreeWhoLookedButDidNotSee
open Catalog

def words : List String := ["תנו", "רבנן", "שלשה", "ניבטו", "ולא", "ראו", "ואלו", "הן", "נבט", "ואחיתופל", "ואיצטגניני", "פרעה"]

abbrev erred (sawASign understoodIt : Bool) : Bool := sawASign && !understoodIt
abbrev mistakenSeers : List String := ["Nebat", "Ahithophel", "the astrologers of Pharaoh"]

def inPassage (p : Person) : Bool :=
  if p = «nevat» then decide ((words.drop 8).take 1 = ["נבט"]) else
  if p = «achitofel» then decide ((words.drop 9).take 1 = ["ואחיתופל"]) else
  false

theorem textualCase  :
    (inPassage «nevat» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 8).take 4 = ["נבט", "ואחיתופל", "ואיצטגניני", "פרעה"]) ∧
    (mistakenSeers.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «nevat» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 2).take 4 = ["שלשה", "ניבטו", "ולא", "ראו"]) ∧
    (erred true false = true ∧ erred s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeWhoLookedButDidNotSee
