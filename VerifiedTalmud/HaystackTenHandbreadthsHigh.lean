import VerifiedTalmud.Catalog
/-! 79a:8. Ten handbreadths is a partition, so they make two eiruvin and not one. Below ten it is no longer a partition, and they make one eiruv. -/
namespace Talmud.HaystackTenHandbreadthsHigh
open Catalog

def words : List String := ["מתני׳", "מתבן", "שבין", "שתי", "חצירות", "גבוה", "עשרה", "טפחים", "מערבין", "שנים", "ואין", "מערבין", "אחד", "אלו", "מאכילין", "מכאן", "ואלו", "מאכילין", "מכאן", "נתמעט", "התבן", "מעשרה", "טפחים", "מערבין", "אחד", "ואין", "מערבין", "שנים:"]

abbrev eruvs (height : Nat) : Nat := if 10 ≤ height then 2 else 1

theorem textualCase  :
    ((words.drop 5).take 8 = ["גבוה", "עשרה", "טפחים", "מערבין", "שנים", "ואין", "מערבין", "אחד"]) ∧
    (eruvs 10 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    ((words.drop 19).take 6 = ["נתמעט", "התבן", "מעשרה", "טפחים", "מערבין", "אחד"]) ∧
    (h < 10 → eruvs h = 1) := by
  refine ⟨by decide, ?_⟩
  unfold eruvs
  split <;> omega

end Talmud.HaystackTenHandbreadthsHigh
