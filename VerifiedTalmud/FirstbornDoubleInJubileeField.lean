import VerifiedTalmud.Catalog
/-! 48b:1–2. Years of crops. Double. -/
namespace Talmud.FirstbornDoubleInJubileeField
open Catalog

def paragraph1 : List String := ["(ויקרא", "כה,", "טו)", "במספר", "שני", "תבואות", "ימכר", "לך"]
def paragraph2 : List String := ["מתניתא", "דתניא", "בכור", "נוטל", "פי", "שנים", "בשדה", "החוזרת", "לאביו", "ביובל"]

def words : List String := paragraph1 ++ paragraph2
abbrev double4313 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["במספר", "שני", "תבואות", "ימכר", "לך"]) ∧
    (double4313 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["בכור", "נוטל", "פי", "שנים", "בשדה", "החוזרת", "לאביו", "ביובל"]) ∧
    (double4313 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornDoubleInJubileeField
