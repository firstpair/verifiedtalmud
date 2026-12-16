import VerifiedTalmud.Catalog
/-! 75b:8. The broad reading looks only for a discharge, including spittle. The narrower reading removes exactly the cases accounted for by spitting alone. Use the distinction in the reply between pouring and spitting. Both candidates satisfy the initial reading. Only the pouring case survives. -/
namespace Talmud.PouringAndSpittingInTheGloss
open Catalog

def words : List String := ["וכרות", "שפכה", "גופיה", "ממאי", "דבאותו", "מקום", "הוא", "אימא", "משפתיה", "שפכה", "כתיב", "במקום", "ששופך"]

abbrev fits946 (discharge spitOnly : Bool) := discharge && !spitOnly

theorem textualCase (d s : Bool) :
    ((words.drop 7).take 2 = ["אימא", "משפתיה"]) ∧
    (d = true ∧ fits946 d s = false ↔ d = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence  :
    ((words.drop 9).take 4 = ["שפכה", "כתיב", "במקום", "ששופך"]) ∧
    (fits946 true true = false ∧ fits946 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PouringAndSpittingInTheGloss
