import VerifiedTalmud.Catalog
/-! 79b:12. The flag says whether in the Land. Allowed. -/
namespace Talmud.NoSmallCattleInIsrael
open Catalog

def words : List String := ["מתני׳", "אין", "מגדלין", "בהמה", "דקה", "בא\"י", "אבל", "מגדלין", "בסוריא", "ובמדברות", "של", "ארץ", "ישראל"]

abbrev raise3869 (inLand : Bool) : Bool := !inLand

theorem textualCase  :
    ((words.drop 1).take 5 = ["אין", "מגדלין", "בהמה", "דקה", "בא\"י"]) ∧
    (raise3869 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["אבל", "מגדלין", "בסוריא"]) ∧
    (raise3869 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSmallCattleInIsrael
