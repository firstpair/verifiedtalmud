import VerifiedTalmud.Catalog
/-! 23a:8. The sick suffer. The ailing. -/
namespace Talmud.ForThisTheSickSuffer
open Catalog

def words : List String := ["על", "דבר", "זה", "ידוו", "הדווים"]

abbrev suffer3650 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["על", "דבר", "זה"]) ∧
    (suffer3650 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["ידוו", "הדווים"]) ∧
    (suffer3650 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForThisTheSickSuffer
