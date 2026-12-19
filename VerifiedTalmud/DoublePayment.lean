import VerifiedTalmud.Catalog
/-! 76a:1. Of. Double. -/
namespace Talmud.DoublePayment
open Catalog

def words : List String := ["תשלום", "דכפל:"]

abbrev double5656 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 1 = ["תשלום"]) ∧
    (double5656 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דכפל:"]) ∧
    (double5656 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoublePayment
