import VerifiedTalmud.Catalog
/-! 26b:3. The flag says whether the omission is havdala. Not repeated: the cup. -/
namespace Talmud.HavdalaOverTheCup
open Catalog

def words : List String := ["ורמינהו", "טעה", "ולא", "הזכיר", "גבורות", "גשמים", "בתחיית", "המתים", "ושאלה", "בברכת", "השנים", "מחזירין", "אותו", "הבדלה", "בחונן", "הדעת", "אין", "מחזירין", "אותו", "מפני", "שיכול", "לאומרה", "על", "הכוס", "קשיא"]

abbrev repeat3329 (havdala : Bool) : Bool := !havdala

theorem textualCase  :
    ((words.drop 1).take 7 = ["טעה", "ולא", "הזכיר", "גבורות", "גשמים", "בתחיית", "המתים"]) ∧
    (repeat3329 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 11 = ["הבדלה", "בחונן", "הדעת", "אין", "מחזירין", "אותו", "מפני", "שיכול", "לאומרה", "על", "הכוס"]) ∧
    (repeat3329 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HavdalaOverTheCup
