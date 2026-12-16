import VerifiedTalmud.Catalog
/-! 13b:10. Complete the interrupted question from 14a. For either grade the eater disqualifies teruma without making it transmit further impurity. The continuation expressly distinguishes disqualification from transmissible impurity. Either grade is incompatible with the stronger outcome in the queried view. -/
namespace Talmud.DisqualificationWithoutOnwardTransmission
open Catalog

def words : List String := ["מאן", "תנא", "האוכל", "אוכל", "ראשון", "והאוכל", "אוכל", "שני", "מפסל", "פסלי", "טמויי"]

abbrev intake236 (d : Nat) := d = 1 ∨ d = 2
abbrev effect236 (d : Nat) (disqualified transmits : Bool) := intake236 d ∧ disqualified = true ∧ transmits = false

theorem textualCase  :
    ((words.drop 2).take 6 = ["האוכל", "אוכל", "ראשון", "והאוכל", "אוכל", "שני"] ∧
     (words.drop 8).take 2 = ["מפסל", "פסלי"]) ∧
    (effect236 1 true false ∧ effect236 2 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["מפסל", "פסלי", "טמויי"]) ∧
    (¬ effect236 1 true true ∧ ¬ effect236 2 true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisqualificationWithoutOnwardTransmission
