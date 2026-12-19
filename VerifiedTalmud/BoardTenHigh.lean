import VerifiedTalmud.Catalog
/-! 10b:1. Ten high. Four cubits. -/
namespace Talmud.BoardTenHigh
open Catalog

def words : List String := ["עושה", "פס", "גבוה", "עשרה", "במשך", "ארבע", "אמות", "ומעמידו", "לארכו", "של", "מבוי"]

abbrev height3948 : Nat := 10

theorem textualCase  :
    ((words.drop 0).take 4 = ["עושה", "פס", "גבוה", "עשרה"]) ∧
    (height3948 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["במשך", "ארבע", "אמות"]) ∧
    (height3948 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoardTenHigh
