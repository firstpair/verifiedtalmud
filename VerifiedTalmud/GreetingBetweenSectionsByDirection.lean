import VerifiedTalmud.Catalog
/-! 14a:1. Read the stated honor condition as governing initiation. Everyone qualifies for a reply under this clause. The implication concerns only the two directions of greeting at this break. -/
namespace Talmud.GreetingBetweenSectionsByDirection
open Catalog

def words : List String := ["ובפרקים", "שואל", "מפני", "הכבוד", "ומשיב", "שלום", "לכל", "אדם"]

abbrev permitted78 (reply honor : Bool) := reply || honor

theorem textualCase (h : Bool) :
    ((words.drop 0).take 8 = ["ובפרקים", "שואל", "מפני", "הכבוד", "ומשיב", "שלום", "לכל", "אדם"]) ∧
    (permitted78 false h ≠ permitted78 true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 1).take 3 = ["שואל", "מפני", "הכבוד"] ∧
     (words.drop 4).take 4 = ["ומשיב", "שלום", "לכל", "אדם"]) ∧
    (permitted78 false h = true → permitted78 true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GreetingBetweenSectionsByDirection
