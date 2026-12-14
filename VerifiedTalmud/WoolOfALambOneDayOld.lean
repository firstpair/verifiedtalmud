import VerifiedTalmud.Catalog
/-! 6b:7. The flags mark clean wool and wool of a lamb one day old. Rav Beivai, citing Rav Asi, gives the white of clean wool from a day-old lamb. Rav Asi is not linked: two catalog entries share the name. The flags mark a lamb wrapped in a cover and one a day old. Such lambs are wrapped from the first day so that their wool stays fit for fine garments. -/
namespace Talmud.WoolOfALambOneDayOld
open Catalog

def words : List String := ["שאת", "כצמר", "לבן:", "מאי", "צמר", "לבן", "אמר", "רב", "ביבי", "אמר", "רב", "אסי", "צמר", "נקי", "בן", "יומו", "שמכבנין", "בו", "למילת"]

abbrev seetWhite (clean dayOld : Bool) := clean && dayOld
abbrev keptForFineWool (wrapped dayOld : Bool) := wrapped && dayOld

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 7).take 2 = ["רב", "ביבי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 12).take 4 = ["צמר", "נקי", "בן", "יומו"]) ∧
    (seetWhite true true = true ∧ seetWhite false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 16).take 3 = ["שמכבנין", "בו", "למילת"]) ∧
    (keptForFineWool true true = true ∧ keptForFineWool false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WoolOfALambOneDayOld
