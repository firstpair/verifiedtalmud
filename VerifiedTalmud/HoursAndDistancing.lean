import VerifiedTalmud.Catalog
/-! 2b:11–12. The flag says whether the prohibition concerns the added hours. The Rabbis made a distancing for a Torah law. -/
namespace Talmud.HoursAndDistancing
open Catalog

def paragraph11 : List String := ["ואידך", "שעות", "דרבנן"]
def paragraph12 : List String := ["ואידך", "הרחקה", "הוא", "דעבוד", "רבנן", "לדאורייתא"]

def words : List String := paragraph11 ++ paragraph12
abbrev rabbinic2282 (hours : Bool) := hours

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואידך", "שעות", "דרבנן"]) ∧
    (rabbinic2282 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["הרחקה", "הוא", "דעבוד", "רבנן", "לדאורייתא"]) ∧
    (rabbinic2282 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoursAndDistancing
