import VerifiedTalmud.Catalog
/-! 66b:18. Abaye transmits two instructions from his mother, concerning a name and a side. Compliance for an instance involving both practices is equivalent to compliance with each in isolation. The model concerns wording alone. With the side fixed as instructed, changing the supplied name changes compliance exactly for a recitation. The parallel result holds for the side of a knot when the name is fixed. -/
namespace Talmud.AbayeAndTheTwoInstructionsFromHisMother
open Catalog

def words : List String := ["אמר", "אביי", "אמרה", "לי", "אם", "כל", "מנייני", "בשמא", "דאימא", "וכל", "קטרי", "בשמאלא"]

def accepted (recital knot mother left : Bool) := (!recital || mother) && (!knot || left)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (m l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "אמרה", "לי", "אם"] ∧
     (words.drop 5).take 4 = ["כל", "מנייני", "בשמא", "דאימא"] ∧
     (words.drop 9).take 3 = ["וכל", "קטרי", "בשמאלא"]) ∧
    (accepted true true m l = (accepted true false m l && accepted false true m l)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> decide

theorem consequence (r k : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 2 = ["בשמא", "דאימא"] ∧
     (words.drop 11).take 1 = ["בשמאלא"]) ∧
    ((accepted r k true true ≠ accepted r k false true ↔ r = true) ∧ (accepted r k true true ≠ accepted r k true false ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

end Talmud.AbayeAndTheTwoInstructionsFromHisMother
