import VerifiedTalmud.Catalog
/-! 4b:8. The first flag marks mourning that is stringent, the second mourning that the Sages relaxed. Ordinary mourning is stringent, so it is not treated lightly. Since the Sages relaxed this mourning, people would come to disregard it, so the bride and groom sleep apart. -/
namespace Talmud.MourningRelaxedByTheSages
open Catalog

def words : List String := ["רב", "אשי", "אמר", "מי", "קמדמית", "אבילותא", "דהכא", "לאבילותא", "דעלמא", "אבילותא", "דעלמא", "חמיר", "ולא", "אתי", "לזלזולי", "ביה", "אבילות", "דהכא", "כיון", "דאקילו", "רבנן", "אתי", "לזלזולי", "ביה"]

abbrev disregarded (stringent relaxedBySages : Bool) := relaxedBySages && !stringent

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["רב", "אשי", "אמר", "מי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 7 = ["אבילותא", "דעלמא", "חמיר", "ולא", "אתי", "לזלזולי", "ביה"]) ∧
    (disregarded true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 6 = ["כיון", "דאקילו", "רבנן", "אתי", "לזלזולי", "ביה"]) ∧
    (disregarded false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MourningRelaxedByTheSages
