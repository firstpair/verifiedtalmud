import VerifiedTalmud.Catalog
/-! 96b:6–7. Two and half out. Disputed? -/
namespace Talmud.ThreeInTwoAndHalfOut
open Catalog

def paragraph6 : List String := ["ואחרים", "סברי", "תלתא", "עול", "תרין", "ופלגא", "נפיק", "פש", "ליה", "כוזא", "וכוזא", "בתרי", "ופלגא", "חמרא", "מעליא", "הוא"]
def paragraph7 : List String := ["וביותר", "מכדי", "מדתו", "מי", "פליגי", "והא", "תנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev good4423 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["תלתא", "עול", "תרין", "ופלגא", "נפיק"]) ∧
    (good4423 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["וביותר", "מכדי", "מדתו", "מי", "פליגי"]) ∧
    (good4423 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeInTwoAndHalfOut
