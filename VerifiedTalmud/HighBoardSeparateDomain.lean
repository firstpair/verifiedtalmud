import VerifiedTalmud.Catalog
/-! 77b:19–20. The flags say whether the board has four cubits and whether it is ten handbreadths high. Below ten, only its size makes it a separate domain. Then it is a separate domain whatever its size, so the lent courtyard does not include it. -/
namespace Talmud.HighBoardSeparateDomain
open Catalog

def paragraph19 : List String := ["ולא", "אמרן", "אלא", "דלא", "גבוה", "עשרה", "אבל", "גבוה", "עשרה", "אע\"ג", "דלא", "הוי", "ארבע", "אמות"]
def paragraph20 : List String := ["ולא", "אמרן", "אלא", "דלית", "ליה"]

def words : List String := paragraph19 ++ paragraph20
abbrev separate2358 (fourCubits tenHigh : Bool) : Bool := fourCubits || tenHigh

theorem textualCase (f : Bool) :
    ((words.drop 0).take 6 = ["ולא", "אמרן", "אלא", "דלא", "גבוה", "עשרה"]) ∧
    (separate2358 f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 6).take 8 = ["אבל", "גבוה", "עשרה", "אע\"ג", "דלא", "הוי", "ארבע", "אמות"]) ∧
    (separate2358 f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HighBoardSeparateDomain
