import VerifiedTalmud.Catalog
/-! 51a:6. The first flag marks that the fall was seen; the second that the animal was found below. Unseen, it is presumed to have jumped. The mishna speaks of an animal known to have fallen from the roof. -/
namespace Talmud.LeftAboveFoundBelow
open Catalog

def words : List String := ["נפלה", "מן", "הגג:", "אמר", "רב", "הונא", "הניח", "בהמה", "למעלה", "ובא", "ומצאה", "למטה", "אין", "חוששין", "משום", "ריסוקי", "אברים"]

abbrev concern (sawFall foundBelow : Bool) : Bool := sawFall && foundBelow

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 11 = ["הניח", "בהמה", "למעלה", "ובא", "ומצאה", "למטה", "אין", "חוששין", "משום", "ריסוקי", "אברים"]) ∧
    (concern false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["נפלה", "מן", "הגג:"]) ∧
    (concern true true = true ∧ concern false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftAboveFoundBelow
