import VerifiedTalmud.Catalog
/-! 35a:11. The flag says whether the matter is her livelihood. One might say otherwise. -/
namespace Talmud.RansomForAWoman
open Catalog

def words : List String := ["ואי", "אשמועינן", "הא", "משום", "דחיותה", "היא", "אבל", "כופר", "אימא"]

abbrev derivable3091 (livelihood : Bool) : Bool := livelihood

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואי", "אשמועינן", "הא", "משום", "דחיותה", "היא"]) ∧
    (derivable3091 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["אבל", "כופר", "אימא"]) ∧
    (derivable3091 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RansomForAWoman
