import VerifiedTalmud.Catalog
/-! 20b:6. Absent an express allocation toward the marriage contract, the unused part is treated as the scroll’s margin. The contrast in the surrounding discussion concerns the unused part alone. Its allocation leaves the written area unchanged. -/
namespace Talmud.TheUnassignedMarginOfTheScroll
open Catalog

def words : List String := ["מאי", "טעמא", "אוירא", "דמגילתא", "הוא"]

abbrev scroll121 (textArea rest : Nat) (assigned : Bool) := textArea + if assigned then 0 else rest

theorem textualCase (t r : Nat) :
    ((words.drop 0).take 5 = ["מאי", "טעמא", "אוירא", "דמגילתא", "הוא"]) ∧
    (scroll121 t r false = t + r) := by
  refine ⟨by decide, ?_⟩
  simp [scroll121]

theorem consequence (t r : Nat) :
    ((words.drop 2).take 3 = ["אוירא", "דמגילתא", "הוא"]) ∧
    (scroll121 t r false - scroll121 t r true = r) := by
  refine ⟨by decide, ?_⟩
  simp [scroll121]

end Talmud.TheUnassignedMarginOfTheScroll
