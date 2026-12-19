import VerifiedTalmud.Catalog
/-! 27b:1. Returned. The flag says whether common. -/
namespace Talmud.CaravansCommonReturn
open Catalog

def words : List String := ["בזמן", "שהבעל", "מודה", "מיהת", "יחזיר", "לאשה", "ואפי'", "לזמן", "מרובה", "ומשני", "כאן", "במקום", "שהשיירות", "מצויות", "כאן", "במקום", "שאין", "השיירות", "מצויות"]

abbrev returned5308 (caravans : Bool) : Bool := !caravans

theorem textualCase  :
    ((words.drop 4).take 5 = ["יחזיר", "לאשה", "ואפי'", "לזמן", "מרובה"]) ∧
    (returned5308 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["כאן", "במקום", "שהשיירות", "מצויות"]) ∧
    (returned5308 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaravansCommonReturn
