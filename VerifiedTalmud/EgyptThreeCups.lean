import VerifiedTalmud.Catalog
/-! 9a:8. In Rava’s reading the third cup remains future. An empty entry represents a future occasion without a named ruler. -/
namespace Talmud.EgyptThreeCups
open Catalog

def mosesTime : List String := ["ששתת", "בימי", "משה"]
def nechoTime : List String := ["ששתת", "בימי", "פרעה", "נכה"]

def occasions : List (Option Person) := [some «moses», some «pharaoh-necho-ii», none]

theorem namedPair : occasions.filterMap id = [«moses»,«pharaoh-necho-ii»] := by decide

theorem future (n : Nat) : occasions[n]? = some none ↔ n = 2 := by
  match n with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [occasions]

theorem namedTime : mosesTime.take 2 = nechoTime.take 2 ∧ mosesTime.length + 1 = nechoTime.length := by decide

end Talmud.EgyptThreeCups
