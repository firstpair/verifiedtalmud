import VerifiedTalmud.Catalog
/-! 103a:4–5. Fix Temple use and the first reconciliation. Only a break in the middle makes the alternative bow inadequate. In the second reconciliation the precaution extends the restriction at the side to the middle. -/
namespace Talmud.MiddleAndSideOfTheBrokenString
open Catalog

def paragraph4 : List String := ["ואיבעית", "אימא", "הא", "והא", "רבנן", "ולא", "קשיא", "כאן", "באמצע", "כאן", "מן", "הצד"]
def paragraph5 : List String := ["ואיבע\"א", "הא", "והא", "באמצע", "מר", "סבר", "גזרינן", "ומר", "סבר", "לא", "גזרינן:"]

def words : List String := paragraph4 ++ paragraph5
abbrev knotAllowed (middle precaution : Bool) := middle && !precaution

theorem textualCase (m : Bool) :
    ((words.drop 2).take 10 = ["הא", "והא", "רבנן", "ולא", "קשיא", "כאן", "באמצע", "כאן", "מן", "הצד"]) ∧
    (knotAllowed m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 13).take 10 = ["הא", "והא", "באמצע", "מר", "סבר", "גזרינן", "ומר", "סבר", "לא", "גזרינן:"]) ∧
    (knotAllowed m true ≠ knotAllowed m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MiddleAndSideOfTheBrokenString
