import VerifiedTalmud.Catalog
/-! 37b:13. A true flag marks redemption as a slave, a false flag redemption as a free man. Rava places the case after the first owner despaired. After despair the first master has no claim in either case. -/
namespace Talmud.RedeemedSlaveAfterDespair
open Catalog

def words : List String := ["רבא", "אמר", "לעולם", "לאחר", "יאוש", "ולשום", "עבד", "ישתעבד", "לרבו", "שני", "לשום", "בן", "חורין", "לא", "ישתעבד", "לא", "לרבו", "ראשון", "ולא", "לרבו", "שני", "לרבו", "שני", "לא", "דהא", "לשום", "בן", "חורין", "פרקיה", "לרבו", "ראשון", "נמי", "לא", "דהא", "לאחר", "יאוש", "הוה"]

abbrev servesSecond (asSlave : Bool) := asSlave
abbrev servesFirst (_asSlave : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["ולשום", "עבד", "ישתעבד", "לרבו", "שני"]) ∧
    (servesSecond s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 8 = ["לא", "ישתעבד", "לא", "לרבו", "ראשון", "ולא", "לרבו", "שני"]) ∧
    ((servesFirst s = false ∧ servesSecond s = false) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RedeemedSlaveAfterDespair
