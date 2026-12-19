import VerifiedTalmud.Catalog
/-! 113b:16. Yes. Scapegoat. -/
namespace Talmud.ScapegoatListed
open Catalog

def words : List String := ["שעיר", "המשתלח:"]

abbrev listed4877 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["שעיר"]) ∧
    (listed4877 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["המשתלח:"]) ∧
    (listed4877 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScapegoatListed
