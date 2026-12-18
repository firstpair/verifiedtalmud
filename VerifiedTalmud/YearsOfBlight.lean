import VerifiedTalmud.Catalog
/-! 106a:8. The flag says whether the year was blighted. No. -/
namespace Talmud.YearsOfBlight
open Catalog

def words : List String := ["מיתיבי", "היתה", "שנת", "שדפון", "וירקון", "או", "שביעית", "או", "שהיו", "שנים", "כשני", "אליהו", "אינו", "עולה", "לו", "מן", "המנין"]

abbrev counts2889 (blight : Bool) : Bool := !blight

theorem textualCase  :
    ((words.drop 1).take 6 = ["היתה", "שנת", "שדפון", "וירקון", "או", "שביעית"]) ∧
    (counts2889 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["אינו", "עולה", "לו", "מן", "המנין"]) ∧
    (counts2889 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YearsOfBlight
