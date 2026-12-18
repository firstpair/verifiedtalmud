import VerifiedTalmud.Catalog
/-! 93b:1. A number of seah. Six. -/
namespace Talmud.SixSeah
open Catalog

def words : List String := ["אלא", "שש", "סאין"]

abbrev measures2560 : Nat := 6

theorem textualCase  :
    ((words.drop 0).take 1 = ["אלא"]) ∧
    (measures2560 > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["שש", "סאין"]) ∧
    (measures2560 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixSeah
