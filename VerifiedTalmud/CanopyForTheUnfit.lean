import VerifiedTalmud.Catalog
/-! 58a:13. Entered the canopy, not consummated. The canopy is effective for those unfit. -/
namespace Talmud.CanopyForTheUnfit
open Catalog

def words : List String := ["אלא", "דקני", "לה", "כשהיא", "ארוסה", "ואיסתתרה", "ונכנסה", "לחופה", "ולא", "נבעלה", "ושמע", "מינה", "יש", "חופה", "לפסולות"]

abbrev canopy2795 (unfit : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 10 = ["אלא", "דקני", "לה", "כשהיא", "ארוסה", "ואיסתתרה", "ונכנסה", "לחופה", "ולא", "נבעלה"]) ∧
    (canopy2795 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ושמע", "מינה", "יש", "חופה", "לפסולות"]) ∧
    (canopy2795 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CanopyForTheUnfit
