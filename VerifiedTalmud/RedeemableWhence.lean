import VerifiedTalmud.Catalog
/-! 19b:8. Asked. Asked. -/
namespace Talmud.RedeemableWhence
open Catalog

def words : List String := ["ומנ\"ל", "דבר", "פדייה", "הוא"]

abbrev asked3842 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ומנ\"ל"]) ∧
    (asked3842 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["דבר", "פדייה", "הוא"]) ∧
    (asked3842 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemableWhence
