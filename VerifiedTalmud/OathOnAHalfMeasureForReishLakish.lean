import VerifiedTalmud.Catalog
/-! 73b:20. The first flag marks an oath that expressly includes a half-measure, the second an oath with no specification at all. Since by his view a half-measure is not forbidden by Torah law, the oath can take hold on it when he spells it out. The express half-measure follows the Rabbis; the alternative is an unspecified oath, which also covers the half-measure. -/
namespace Talmud.OathOnAHalfMeasureForReishLakish
open Catalog

def words : List String := ["וריש", "לקיש", "אמר", "אי", "אתה", "מוצא", "אלא", "במפרש", "חצי", "שיעור", "ואליבא", "דרבנן", "או", "בסתם"]

abbrev oathApplies (explicitHalf unspecified : Bool) : Bool := explicitHalf || unspecified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 7 = ["אי", "אתה", "מוצא", "אלא", "במפרש", "חצי", "שיעור"]) ∧
    (oathApplies true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 4 = ["ואליבא", "דרבנן", "או", "בסתם"]) ∧
    (oathApplies e true = true ∧ oathApplies false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OathOnAHalfMeasureForReishLakish
