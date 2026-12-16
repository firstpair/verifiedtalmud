import VerifiedTalmud.Catalog
/-! 22a:1. The hypothesis makes the obligation to contribute decisive for access to salt. The court permits priests to use salt with offerings even on the premise that they have no contribution obligation. -/
namespace Talmud.CourtPermissionForPriestlySalt
open Catalog

def words : List String := ["כי", "זכי", "להו", "רחמנא", "לישראל", "דאית", "להו", "לשכה", "לכהנים", "דלית", "להו", "לשכה", "לא", "זכי", "להו", "רחמנא", "קמ\"ל"]

abbrev use705 (liable priest decree : Bool) := liable || (priest && decree)

theorem textualCase (l p : Bool) :
    ((words.drop 4).take 8 = ["לישראל", "דאית", "להו", "לשכה", "לכהנים", "דלית", "להו", "לשכה"]) ∧
    (use705 l p false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (l p : Bool) :
    ((words.drop 12).take 5 = ["לא", "זכי", "להו", "רחמנא", "קמ\"ל"]) ∧
    (use705 l p true ≠ use705 l p false ↔ l = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.CourtPermissionForPriestlySalt
