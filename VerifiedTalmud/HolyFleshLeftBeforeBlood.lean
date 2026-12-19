import VerifiedTalmud.Catalog
/-! 6b:1. Most holy. Before sprinkling. -/
namespace Talmud.HolyFleshLeftBeforeBlood
open Catalog

def words : List String := ["מתני׳", "בשר", "קדשי", "קדשים", "שיצא", "לפני", "זריקת", "דמים"]

abbrev before5615 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["בשר", "קדשי", "קדשים"]) ∧
    (before5615 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["שיצא", "לפני", "זריקת", "דמים"]) ∧
    (before5615 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HolyFleshLeftBeforeBlood
