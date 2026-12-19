import VerifiedTalmud.Catalog
/-! 86a:7. Three. Three each. -/
namespace Talmud.ThreeOlivesThreeOils
open Catalog

def words : List String := ["מתני׳", "שלשה", "זיתים", "הן", "ובהן", "שלשה", "שלשה", "שמנים"]

abbrev oils4330 : Nat := 3

theorem textualCase  :
    ((words.drop 1).take 3 = ["שלשה", "זיתים", "הן"]) ∧
    (oils4330 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ובהן", "שלשה", "שלשה", "שמנים"]) ∧
    (oils4330 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOlivesThreeOils
