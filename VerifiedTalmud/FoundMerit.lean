import VerifiedTalmud.Catalog
/-! 42a:11. The mishna. Asked. -/
namespace Talmud.FoundMerit
open Catalog

def words : List String := ["(מצאו", "לו", "זכות", "כו'):", "לא", "ראו", "מאי"]

abbrev asked3618 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 2 = ["לו", "זכות"]) ∧
    (asked3618 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["לא", "ראו", "מאי"]) ∧
    (asked3618 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundMerit
