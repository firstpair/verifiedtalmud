import VerifiedTalmud.Catalog
/-! 102a:12. A true flag denotes an Israelite and a false flag a descendant of Noah. For a descendant of Noah all agree that the warning covers impure species as well as pure ones. -/
namespace Talmud.NoahideLimbDispute
open Catalog

def words : List String := ["אמר", "רב", "גידל", "אמר", "רב", "מחלוקת", "בישראל", "אבל", "בבן", "נח", "דברי", "הכל", "מוזהר", "על", "הטמאין", "כטהורין"]

abbrev disputed (israelite : Bool) := israelite

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 2).take 1 = ["גידל"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["גידל", "אמר", "רב"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 2 = ["מחלוקת", "בישראל"]) ∧
    (disputed i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 9 = ["אבל", "בבן", "נח", "דברי", "הכל", "מוזהר", "על", "הטמאין", "כטהורין"]) ∧
    (disputed a ≠ disputed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoahideLimbDispute
