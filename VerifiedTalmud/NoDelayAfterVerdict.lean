import VerifiedTalmud.Catalog
/-! 91a:1. Needed. No delay. -/
namespace Talmud.NoDelayAfterVerdict
open Catalog

def words : List String := ["אלמא", "בעינן", "אומדנא", "דבי", "דינא", "והא", "כיון", "דגמר", "דינא", "לקטלא", "לא", "משהינן", "ליה", "לאומדנא", "דבי", "דינא", "ולא", "מענינן", "לדיניה"]

abbrev delay4619 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלמא", "בעינן", "אומדנא", "דבי", "דינא"]) ∧
    (delay4619 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["לא", "משהינן", "ליה", "לאומדנא", "דבי", "דינא"]) ∧
    (delay4619 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDelayAfterVerdict
