import VerifiedTalmud.Catalog
/-! 44b:8. Swear and do not pay. The flag says whether hired. -/
namespace Talmud.SwearAndTake
open Catalog

def words : List String := ["מתני׳", "כל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין", "ואלו", "נשבעין", "ונוטלין", "השכיר", "והנגזל", "והנחבל", "ושכנגדו", "חשוד", "על", "השבועה", "וחנוני", "על", "פנקסו"]

abbrev take4409 (hired : Bool) : Bool := hired

theorem textualCase  :
    ((words.drop 1).take 6 = ["כל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין"]) ∧
    (take4409 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ואלו", "נשבעין", "ונוטלין", "השכיר"]) ∧
    (take4409 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwearAndTake
