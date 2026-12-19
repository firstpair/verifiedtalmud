import VerifiedTalmud.Catalog
/-! 16a:1–2. Does not connect. Connects. -/
namespace Talmud.MoistLiquidConnection
open Catalog

def paragraph1 : List String := ["הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור", "לא", "לטומאה", "ולא", "לטהרה"]
def paragraph2 : List String := ["לא", "צריכא", "דאיכא", "טופח", "להטפיח", "הא", "נמי", "תנינא", "טופח", "להטפיח", "חיבור"]

def words : List String := paragraph1 ++ paragraph2
abbrev connects4441 (moistEnoughToMoisten : Bool) : Bool := moistEnoughToMoisten

theorem textualCase  :
    ((words.drop 0).take 6 = ["הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור"]) ∧
    (connects4441 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["טופח", "להטפיח", "חיבור"]) ∧
    (connects4441 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoistLiquidConnection
