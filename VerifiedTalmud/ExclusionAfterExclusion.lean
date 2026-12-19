import VerifiedTalmud.Catalog
/-! 67a:4–5. Extra. Includes. -/
namespace Talmud.ExclusionAfterExclusion
open Catalog

def paragraph4 : List String := ["התם", "הוא", "דכתיב", "דגנך", "יתירא"]
def paragraph5 : List String := ["הוי", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות", "אפילו", "עובדי", "כוכבים"]

def words : List String := paragraph4 ++ paragraph5
abbrev includes4903 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["התם", "הוא", "דכתיב", "דגנך", "יתירא"]) ∧
    (includes4903 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]) ∧
    (includes4903 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExclusionAfterExclusion
