import VerifiedTalmud.Catalog
/-! 19a:20. Model Rav Hisda’s warning using the common criterion explained on 19b. Let true mean that the ruling accepts the case. Assume a common decisive criterion for the two rulings. A reversal negates the second verdict. -/
namespace Talmud.HisdaUrgesConsistency
open Catalog

def words : List String := ["א\"ל", "רב", "חסדא", "לא", "תהדר", "בך"]

abbrev consistent (first second : Bool) := first = second

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 5 = ["רב", "חסדא", "לא", "תהדר", "בך"]) ∧
    (consistent true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 3 = ["לא", "תהדר", "בך"]) ∧
    (consistent a b → ¬ consistent a (!b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HisdaUrgesConsistency
