import VerifiedTalmud.Catalog
/-! 13b:1. Yes. Here. -/
namespace Talmud.HereHeAgrees
open Catalog

def words : List String := ["קמ\"ל", "דבהא", "מודה:"]

abbrev agrees5492 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["קמ\"ל"]) ∧
    (agrees5492 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["דבהא", "מודה:"]) ∧
    (agrees5492 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HereHeAgrees
