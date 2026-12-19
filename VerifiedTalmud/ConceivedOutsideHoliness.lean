import VerifiedTalmud.Catalog
/-! 18a:1. Not in holiness. In holiness. -/
namespace Talmud.ConceivedOutsideHoliness
open Catalog

def words : List String := ["וכאן", "שהורתו", "שלא", "בקדושה", "ולידתו", "בקדושה"]

abbrev holyBirth4057 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכאן", "שהורתו", "שלא", "בקדושה"]) ∧
    (holyBirth4057 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ולידתו", "בקדושה"]) ∧
    (holyBirth4057 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConceivedOutsideHoliness
