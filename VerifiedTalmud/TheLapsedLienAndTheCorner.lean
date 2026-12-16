import VerifiedTalmud.Catalog
/-! 16b:1–2. The first field records collection and the second whether the monetary bar to lashes is absent. Liability survives even when collection has no recipient. The prohibition of complete reaping is followed by the positive instruction to leave produce. The question does not yet decide the remedy. -/
namespace Talmud.TheLapsedLienAndTheCorner
open Catalog

def paragraph1 : List String := ["התם", "גברא", "בר", "תשלומין", "הוא", "ושיעבודא", "דגר", "הוא", "דקא", "פקע"]
def paragraph2 : List String := ["והא", "איכא", "פאה", "דרחמנא", "אמר", "(ויקרא", "כג,", "כב)", "לא", "תכלה", "פאת", "וגו'", "לעני", "ולגר", "תעזוב", "אותם", "וגו'"]

def words : List String := paragraph1 ++ paragraph2
abbrev collateral435 (liable claimant : Bool) := (liable && claimant, !liable)
abbrev corner435 := ["do not reap all","leave for poor and convert"]

theorem textualCase  :
    ((words.drop 1).take 9 = ["גברא", "בר", "תשלומין", "הוא", "ושיעבודא", "דגר", "הוא", "דקא", "פקע"]) ∧
    (collateral435 true false = (false,false) ∧ (collateral435 true true).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["והא", "איכא", "פאה"] ∧
     (words.drop 18).take 9 = ["לא", "תכלה", "פאת", "וגו'", "לעני", "ולגר", "תעזוב", "אותם", "וגו'"]) ∧
    (corner435.head? = some "do not reap all" ∧ corner435[1]? = some "leave for poor and convert") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLapsedLienAndTheCorner
