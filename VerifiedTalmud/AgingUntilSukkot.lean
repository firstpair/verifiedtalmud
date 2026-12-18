import VerifiedTalmud.Catalog
/-! 98b:1. The flag says whether it is before Sukkot. Until the festival. -/
namespace Talmud.AgingUntilSukkot
open Catalog

def words : List String := ["תאנא", "ומיישן", "והולך", "עד", "החג:"]

abbrev responsible2845 (beforeSukkot : Bool) : Bool := beforeSukkot

theorem textualCase  :
    ((words.drop 0).take 1 = ["תאנא"]) ∧
    (responsible2845 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["ומיישן", "והולך", "עד", "החג:"]) ∧
    (responsible2845 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgingUntilSukkot
