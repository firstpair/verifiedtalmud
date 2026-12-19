import VerifiedTalmud.Catalog
/-! 111a:4. He does not apply dayyo. Dayyo is from the Torah. -/
namespace Talmud.DayyoFromTorah
open Catalog

def words : List String := ["ותנא", "קמא", "לא", "דריש", "דיו", "והא", "דיו", "דאורייתא", "הוא"]

abbrev torah3628 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ותנא", "קמא", "לא", "דריש", "דיו"]) ∧
    (torah3628 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["והא", "דיו", "דאורייתא", "הוא"]) ∧
    (torah3628 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DayyoFromTorah
