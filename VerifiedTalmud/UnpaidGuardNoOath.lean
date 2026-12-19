import VerifiedTalmud.Catalog
/-! 42b:20. Does not swear. Taught. -/
namespace Talmud.UnpaidGuardNoOath
open Catalog

def words : List String := ["שומר", "חנם", "אינו", "נשבע:", "מנא", "הני", "מילי", "דתנו", "רבנן"]

abbrev swears4231 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["שומר", "חנם", "אינו", "נשבע:"]) ∧
    (swears4231 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["מנא", "הני", "מילי", "דתנו", "רבנן"]) ∧
    (swears4231 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnpaidGuardNoOath
