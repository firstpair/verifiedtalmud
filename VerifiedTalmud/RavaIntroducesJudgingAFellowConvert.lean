import VerifiedTalmud.Catalog
/-! 101b:18. Only the attribution is on this side. The distinction between courts appears on Yevamot 102a. Assume 102a:1–2. For this comparison ordinary jurisdiction over a fellow convert is given, while halitza requires both parental conditions. -/
namespace Talmud.RavaIntroducesJudgingAFellowConvert
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev speaker := «rava»
abbrev eligible (special fellow mother father : Bool) := if special then mother && father else fellow || mother

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (speaker = «rava» ∧ words.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (eligible false true m f ≠ eligible true true m f ↔ m = false ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.RavaIntroducesJudgingAFellowConvert
