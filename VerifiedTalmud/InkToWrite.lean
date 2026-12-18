import VerifiedTalmud.Catalog
/-! 79b:7. Enough for two letters. To write. -/
namespace Talmud.InkToWrite
open Catalog

def words : List String := ["דיו", "כדי", "לכתוב:"]

abbrev letters3452 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 1 = ["דיו"]) ∧
    (letters3452 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["כדי", "לכתוב:"]) ∧
    (letters3452 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InkToWrite
