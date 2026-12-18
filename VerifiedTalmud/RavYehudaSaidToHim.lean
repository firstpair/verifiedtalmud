import VerifiedTalmud.Catalog
/-! 27b:17. Rav Yehuda. To him. -/
namespace Talmud.RavYehudaSaidToHim
open Catalog

def words : List String := ["א\"ל"]

abbrev speaker3406 : String := "Rav Yehuda"

theorem textualCase  :
    ((words.drop 0).take 1 = ["א\"ל"]) ∧
    (speaker3406 = "Rav Yehuda") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["א\"ל"]) ∧
    (speaker3406 = "Rav Yehuda") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavYehudaSaidToHim
