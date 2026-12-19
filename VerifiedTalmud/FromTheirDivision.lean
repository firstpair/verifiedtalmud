import VerifiedTalmud.Catalog
/-! 55b:4–5. From their portion. Entirely for this. -/
namespace Talmud.FromTheirDivision
open Catalog

def paragraph4 : List String := ["אנן", "מחלקם", "קאמרינן"]
def paragraph5 : List String := ["ואימא", "כוליה", "להכי", "הוא", "דאתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev division4291 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אנן", "מחלקם", "קאמרינן"]) ∧
    (division4291 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["ואימא", "כוליה", "להכי", "הוא", "דאתא"]) ∧
    (division4291 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromTheirDivision
