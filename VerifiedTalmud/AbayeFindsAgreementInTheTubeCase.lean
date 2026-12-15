import VerifiedTalmud.Catalog
/-! 21b:25. He speaks of the tube case. The two sides are anonymous here and true denotes purity. No. Both yield purity, and the closing phrase explicitly negates disagreement. No other case is settled by this result. -/
namespace Talmud.AbayeFindsAgreementInTheTubeCase
open Catalog

def words : List String := ["אמר", "אביי", "בשפופרת", "כולי", "עלמא", "לא", "פליגי", "דטהורה"]

abbrev reportedBy : Person := «abaye»
abbrev tubeRuling (_side : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "בשפופרת", "כולי", "עלמא"]) ∧
    (reportedBy = «abaye» ∧ tubeRuling s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 3 = ["לא", "פליגי", "דטהורה"]) ∧
    (tubeRuling true = tubeRuling false ∧ (words.reverse.take 3).reverse = ["לא","פליגי","דטהורה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeFindsAgreementInTheTubeCase
