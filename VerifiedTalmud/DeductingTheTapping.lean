import VerifiedTalmud.Catalog
/-! 99b:11. Price, effort and tapping cost in dinars. The cost of tapping. -/
namespace Talmud.DeductingTheTapping
open Catalog

def words : List String := ["ומנכי", "ליה", "אגר", "טירחיה", "ודמי", "ברזנייתא:"]

abbrev owed2736 (price effort tapping : Nat) : Nat := price - effort - tapping

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומנכי", "ליה", "אגר", "טירחיה"]) ∧
    (owed2736 5 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ודמי", "ברזנייתא:"]) ∧
    (owed2736 5 0 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeductingTheTapping
