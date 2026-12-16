import VerifiedTalmud.Catalog
/-! 49b:21. The flag denotes an ordinary guarantor for the marriage settlement. Test whether an asserted obligation is compatible with this line alone. The scoped constraint is silent on other guarantees. Either proposed outcome outside its scope remains compatible. -/
namespace Talmud.TheOrdinaryKetubaGuarantor
open Catalog

def words : List String := ["איתמר", "ערב", "דכתובה", "דברי", "הכל", "לא", "משתעבד"]

abbrev compatible110 (ordinaryKetuba bound : Bool) := !(ordinaryKetuba && bound)

theorem textualCase (b : Bool) :
    ((words.drop 1).take 6 = ["ערב", "דכתובה", "דברי", "הכל", "לא", "משתעבד"]) ∧
    (compatible110 true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 1).take 2 = ["ערב", "דכתובה"] ∧
     (words.drop 5).take 2 = ["לא", "משתעבד"]) ∧
    (compatible110 false b = true ∧ compatible110 false (!b) = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheOrdinaryKetubaGuarantor
