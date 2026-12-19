import VerifiedTalmud.Catalog
/-! 97a:1. Purged. Hot water. -/
namespace Talmud.SpitAndGrillPurged
open Catalog

def words : List String := ["השפוד", "והאסכלא", "מגעילן", "בחמין:"]

abbrev hot4377 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["השפוד", "והאסכלא"]) ∧
    (hot4377 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["מגעילן", "בחמין:"]) ∧
    (hot4377 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpitAndGrillPurged
