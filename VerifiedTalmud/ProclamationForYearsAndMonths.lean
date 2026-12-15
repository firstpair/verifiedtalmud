import VerifiedTalmud.Catalog
/-! 8b:11. Count only the explicit sanctifying declarations under the Sages’ interpretation. Years here are Jubilee years. Compare the stated obligation with the rejected extension to months. -/
namespace Talmud.ProclamationForYearsAndMonths
open Catalog

def words : List String := ["ורבנן", "שנים", "אתה", "מקדש", "ואי", "אתה", "מקדש", "חדשים"]

abbrev proclamations (jubilees months : Nat) := jubilees + 0 * months

theorem textualCase (y m n : Nat) :
    ((words.drop 0).take 8 = ["ורבנן", "שנים", "אתה", "מקדש", "ואי", "אתה", "מקדש", "חדשים"]) ∧
    (proclamations y (m+n) = proclamations y m) := by
  refine ⟨by decide, ?_⟩
  simp [proclamations]

theorem consequence (y m : Nat) :
    ((words.drop 1).take 7 = ["שנים", "אתה", "מקדש", "ואי", "אתה", "מקדש", "חדשים"]) ∧
    (proclamations y m = y + m ↔ m = 0) := by
  refine ⟨by decide, ?_⟩
  simp [proclamations]

end Talmud.ProclamationForYearsAndMonths
