import VerifiedTalmud.Catalog
/-! 40b:16. Like a calf’s. Like a goose’s. -/
namespace Talmud.CalfEyeGooseEye
open Catalog

def words : List String := ["עינו", "אחת", "גדולה", "וכו':", "תנא", "גדולה", "כשל", "עגל", "קטנה", "כשל", "אווז:"]

abbrev size3076 (large : Bool) : String := if large then "calf" else "goose"

theorem textualCase  :
    ((words.drop 4).take 4 = ["תנא", "גדולה", "כשל", "עגל"]) ∧
    (size3076 true = "calf") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["קטנה", "כשל", "אווז:"]) ∧
    (size3076 false = "goose") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CalfEyeGooseEye
