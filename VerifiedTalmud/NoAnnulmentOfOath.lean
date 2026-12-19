import VerifiedTalmud.Catalog
/-! 29b:1. So that. No annulment for their oath. -/
namespace Talmud.NoAnnulmentOfOath
open Catalog

def words : List String := ["אלא", "כי", "היכי", "דלא", "תהוי", "הפרה", "לשבועתייהו:"]

abbrev annul4067 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "כי", "היכי"]) ∧
    (annul4067 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["דלא", "תהוי", "הפרה", "לשבועתייהו:"]) ∧
    (annul4067 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoAnnulmentOfOath
