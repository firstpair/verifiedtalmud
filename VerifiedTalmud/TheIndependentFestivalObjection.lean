import VerifiedTalmud.Catalog
/-! 9b:1. Restrict this route to the view that the second occasion makes up for the first and assume that the premise about the first holds. The question challenges this route alone. The model leaves other possible explanations open. -/
namespace Talmud.TheIndependentFestivalObjection
open Catalog

def words : List String := ["שני", "תשלומין", "דראשון", "הוא", "אלא", "למ\"ד", "שני", "רגל", "בפני", "עצמו", "הוא", "מאי", "איכא", "למימר"]

abbrev borrows79 (independent firstApplies : Bool) := !independent && firstApplies

theorem textualCase (i : Bool) :
    ((words.drop 0).take 4 = ["שני", "תשלומין", "דראשון", "הוא"] ∧
     (words.drop 6).take 5 = ["שני", "רגל", "בפני", "עצמו", "הוא"]) ∧
    (borrows79 i true = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 6).take 8 = ["שני", "רגל", "בפני", "עצמו", "הוא", "מאי", "איכא", "למימר"]) ∧
    (borrows79 true a = borrows79 true b ∧ borrows79 true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheIndependentFestivalObjection
