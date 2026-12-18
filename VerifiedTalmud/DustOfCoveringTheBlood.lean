import VerifiedTalmud.Catalog
/-! 17a:19–20. The flag says whether the dust is for covering blood. An accessory to a mitzva but no benefit. -/
namespace Talmud.DustOfCoveringTheBlood
open Catalog

def paragraph19 : List String := ["והאיכא", "נמי", "עפר", "כיסוי", "הדם"]
def paragraph20 : List String := ["התם", "הכשר", "מצוה", "איכא", "הנאה", "ליכא"]

def words : List String := paragraph19 ++ paragraph20
abbrev benefit2641 (covering : Bool) : Bool := !covering

theorem textualCase  :
    ((words.drop 0).take 5 = ["והאיכא", "נמי", "עפר", "כיסוי", "הדם"]) ∧
    (benefit2641 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["התם", "הכשר", "מצוה", "איכא", "הנאה", "ליכא"]) ∧
    (benefit2641 true = false ∧ benefit2641 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DustOfCoveringTheBlood
