import VerifiedTalmud.Catalog
/-! 41a:6–7. The flag says the fold is fastened; the Rabbis require fringes regardless, Rabbi Shimon (bar Yoḥai, in a baraita) exempts an unfastened fold. It is needed for a fold held with pins rather than sewn; then Rabbi Shimon agrees that it needs fringes. -/
namespace Talmud.FoldedCloakFastenedWithPins
open Catalog

def paragraph6 : List String := ["ת\"ר", "טלית", "כפולה", "חייבת", "בציצית", "ורבי", "שמעון", "פוטר", "ושוין", "שאם", "כפלה", "ותפרה", "שחייבת"]
def paragraph7 : List String := ["תפרה", "פשיטא", "לא", "צריכא", "דנקטה", "בסיכי"]

def words : List String := paragraph6 ++ paragraph7
abbrev foldNeedsFringes (p : Person) (fastened : Bool) : Bool := if p = «shimon-bar-yochai» then fastened else true
abbrev rabbisFold (fastened : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 7 = ["טלית", "כפולה", "חייבת", "בציצית", "ורבי", "שמעון", "פוטר"]) ∧
    (foldNeedsFringes «shimon-bar-yochai» a = a ∧ rabbisFold a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 4 = ["לא", "צריכא", "דנקטה", "בסיכי"]) ∧
    (foldNeedsFringes «shimon-bar-yochai» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoldedCloakFastenedWithPins
