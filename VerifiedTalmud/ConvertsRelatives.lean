import VerifiedTalmud.Catalog
/-! 58a:4. Relatives: 0 father’s wife, 1 brother’s wife, 2 father’s brother’s wife. The flag says whether he is a convert. His father’s wife, once widowed or divorced. -/
namespace Talmud.ConvertsRelatives
open Catalog

def words : List String := ["ומותר", "באשת", "אחיו", "ובאשת", "אחי", "אביו", "ושאר", "כל", "עריות", "מותרות", "לו", "לאתויי", "אשת", "אביו"]

abbrev permitted2434 (convert : Bool) (relative : Nat) : Bool := convert

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומותר", "באשת", "אחיו", "ובאשת", "אחי", "אביו"]) ∧
    (permitted2434 true 1 = true ∧ permitted2434 true 2 = true ∧ permitted2434 false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["לאתויי", "אשת", "אביו"]) ∧
    (permitted2434 true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsRelatives
