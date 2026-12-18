import VerifiedTalmud.Catalog
/-! 57b:8. The flag says whether another way exists. He is forced, yet must still restrain himself. -/
namespace Talmud.WickedOrForced
open Catalog

def words : List String := ["היכי", "דמי", "אי", "דאיכא", "דרכא", "אחריתא", "רשע", "הוא", "אי", "דליכא", "דרכא", "אחריתא", "אנוס", "הוא", "לעולם", "דליכא", "דרכא", "אחריתא", "ואפ\"ה", "מיבעי", "ליה", "למינס", "נפשיה"]

abbrev status2243 (otherWay : Bool) : String := if otherWay then "wicked" else "forced"

theorem textualCase  :
    ((words.drop 2).take 6 = ["אי", "דאיכא", "דרכא", "אחריתא", "רשע", "הוא"]) ∧
    (status2243 true = "wicked") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["אי", "דליכא", "דרכא", "אחריתא", "אנוס", "הוא"]) ∧
    (status2243 false = "forced") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WickedOrForced
