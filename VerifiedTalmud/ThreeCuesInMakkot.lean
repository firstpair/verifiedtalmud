import VerifiedTalmud.Catalog
/-! 11a:3. The aligned explanation distinguishes the Rabbis, the dispute with Neḥemya and the scrolls. The abbreviated cues are preserved without treating them as full names. The final two tokens preserve the order of the remaining disputes, including the closing parenthesis. -/
namespace Talmud.ThreeCuesInMakkot
open Catalog

def words : List String := ["(סימנ\"י", "רבנ\"ן", "מהמנ\"י", "וספר\"י)"]

abbrev cues := words.drop 1

theorem textualCase  :
    ((words.drop 0).take 2 = ["(סימנ\"י", "רבנ\"ן"]) ∧
    (cues.length = 3 ∧ cues.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["מהמנ\"י", "וספר\"י)"]) ∧
    (cues.drop 1 = ["מהמנ\"י","וספר\"י)"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeCuesInMakkot
