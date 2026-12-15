import VerifiedTalmud.Catalog
/-! 55b:1. Assume qualifying roads and public trails as enumerated. Test inclusion in this list only. Use one flag for regular use in each of the two seasons. -/
namespace Talmud.PermanentTrailsAtTheFieldBoundary
open Catalog

def words : List String := ["ודרך", "הרבים", "ודרך", "היחיד", "ושביל", "הרבים", "ושביל", "היחיד", "הקבוע", "בין", "בימות", "החמה", "ובין", "בימות", "הגשמים"]

abbrev permanent (summer rains : Bool) := summer && rains
abbrev listed (road publicPath summer rains : Bool) := road || publicPath || permanent summer rains

theorem textualCase (s r : Bool) :
    ((words.drop 0).take 6 = ["ודרך", "הרבים", "ודרך", "היחיד", "ושביל", "הרבים"]) ∧
    (listed true false s r = true ∧ listed false true s r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 6).take 9 = ["ושביל", "היחיד", "הקבוע", "בין", "בימות", "החמה", "ובין", "בימות", "הגשמים"]) ∧
    (listed false false s r = true ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.PermanentTrailsAtTheFieldBoundary
