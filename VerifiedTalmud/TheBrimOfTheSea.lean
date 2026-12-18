import VerifiedTalmud.Catalog
/-! 14a:20. The flag says whether the brim must be counted. Its brim, which would break the ratio. -/
namespace Talmud.TheBrimOfTheSea
open Catalog

def words : List String := ["והא", "איכא", "שפתו"]

abbrev ratioHolds2511 (brimCounted : Bool) : Bool := !brimCounted

theorem textualCase  :
    ((words.drop 0).take 2 = ["והא", "איכא"]) ∧
    (ratioHolds2511 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["שפתו"]) ∧
    (ratioHolds2511 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBrimOfTheSea
