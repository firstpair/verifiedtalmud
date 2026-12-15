import VerifiedTalmud.Catalog
/-! 35b:9–11. With two generalizations and a detail an item like the detail in one aspect is included; with two details and a generalization it must be alike in two aspects. The first flag marks the method of detail and generalization, the second leaves of the vine. Under detail and generalization even leaves are forbidden; under restriction and amplification tendrils are, leaves are not. -/
namespace Talmud.TwoGeneralizationsAndOneAspect
open Catalog

def paragraph9 : List String := ["איכא", "דאילו", "תרתין", "כללי", "ופרטא", "אי", "איכא", "פרטא", "דדמי", "ליה", "אפילו", "בחד", "צד", "מרבינן", "תרי", "פרטי", "וכללא", "אי", "איכא", "פרטא", "דדמי", "משני", "צדדין", "מרבינן", "בחד", "צד", "לא", "מרבינן"]
def paragraph10 : List String := ["מכדי", "פרט", "וכלל", "נעשה", "כלל", "מוסף", "על", "הפרט", "ואיתרבי", "כל", "מילי", "ומיעט", "וריבה", "נמי", "ריבה", "הכל", "ואיתרבי", "כל", "מילי", "מאי", "איכא", "בין", "מיעט", "וריבה", "לפרט", "וכלל"]
def paragraph11 : List String := ["איכא", "דאילו", "פרט", "וכלל", "מרבינן", "אפילו", "עלין", "ולולבין", "ומיעט", "וריבה", "לולבין", "אין", "עלין", "לא:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev includes (twoGeneralizations : Bool) (aspects : Nat) : Bool := if twoGeneralizations then aspects ≥ 1 else aspects ≥ 2
abbrev forbiddenPart (detailThenGeneral leaves : Bool) : Bool := detailThenGeneral || !leaves

theorem textualCase  :
    ((words.drop 17).take 7 = ["אי", "איכא", "פרטא", "דדמי", "משני", "צדדין", "מרבינן"]) ∧
    (includes true 1 = true ∧ includes false 1 = false ∧ includes false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 62).take 4 = ["ומיעט", "וריבה", "לולבין", "אין"]) ∧
    (forbiddenPart true l = true ∧ forbiddenPart false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoGeneralizationsAndOneAspect
