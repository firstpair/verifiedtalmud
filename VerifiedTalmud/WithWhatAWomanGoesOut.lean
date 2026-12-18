import VerifiedTalmud.Catalog
/-! 57a:1. The flag says whether it is an ornament. A burden. -/
namespace Talmud.WithWhatAWomanGoesOut
open Catalog

def words : List String := ["מתני׳", "במה", "אשה", "יוצאה", "ובמה", "אינה", "יוצאה"]

abbrev mayGo3368 (ornament : Bool) : Bool := ornament

theorem textualCase  :
    ((words.drop 0).take 4 = ["מתני׳", "במה", "אשה", "יוצאה"]) ∧
    (mayGo3368 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["ובמה", "אינה", "יוצאה"]) ∧
    (mayGo3368 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithWhatAWomanGoesOut
