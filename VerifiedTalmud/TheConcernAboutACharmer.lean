import VerifiedTalmud.Catalog
/-! 121b:1. The dissent introduced at the end of 121a considers a possible charmer. Without the pressure argument, even a possibility suffices to retain this specific doubt. The first tanna assumes that the pressure of the fall defeats the proposed protection. Under that assumption the possibility ceases to distinguish the cases. -/
namespace Talmud.TheConcernAboutACharmer
open Catalog

def words : List String := ["שמא", "חבר", "הוא", "ות\"ק", "אגב", "איצצא", "מזקי", "ליה"]

abbrev doubt957 (possibleCharmer pressureOverrides : Bool) := possibleCharmer && !pressureOverrides

theorem textualCase (c : Bool) :
    ((words.drop 0).take 3 = ["שמא", "חבר", "הוא"]) ∧
    (doubt957 c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 3).take 5 = ["ות\"ק", "אגב", "איצצא", "מזקי", "ליה"]) ∧
    (doubt957 c true = false ∧ (doubt957 c true ≠ doubt957 c false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheConcernAboutACharmer
