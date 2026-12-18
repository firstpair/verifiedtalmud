import VerifiedTalmud.Catalog
/-! 133a:8. The flag says whether he was busy teaching. His schedule constrained him. -/
namespace Talmud.HisScheduleConstrainedHim
open Catalog

def words : List String := ["ולפרוס", "ידיה", "אנסיה", "ליה", "עידניה"]

abbrev blessed2747 (busy : Bool) : Bool := !busy

theorem textualCase  :
    ((words.drop 0).take 2 = ["ולפרוס", "ידיה"]) ∧
    (blessed2747 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["אנסיה", "ליה", "עידניה"]) ∧
    (blessed2747 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisScheduleConstrainedHim
