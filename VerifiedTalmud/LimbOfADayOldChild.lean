import VerifiedTalmud.Catalog
/-! 78a:1. The first flag selects Rabbi Natan’s view; false selects Rabbi Shimon ben Elazar’s, for whom that amount equals the small limb of an adult. The second records that the oil also covers an adult’s small limb. The flags record a small limb and a day-old child; the measure is the small limb of such a child. -/
namespace Talmud.LimbOfADayOldChild
open Catalog

def words : List String := ["וליתא", "דרבי", "ינאי", "והכא", "בהא", "קמיפלגי", "ר\"ש", "בן", "אלעזר", "סבר", "אבר", "קטן", "דגדול", "ואבר", "גדול", "דקטן", "בן", "יומו", "כי", "הדדי", "נינהו", "ורבי", "נתן", "סבר", "אבר", "קטן", "דגדול", "אין", "אבר", "גדול", "דקטן", "בן", "יומו", "לא", "מאי", "הוי", "עלה", "תא", "שמע", "דתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "שמן", "כדי", "לסוך", "אבר", "קטן", "של", "קטן", "בן", "יומו:"]

abbrev liable (natanView coversSmallLimbOfAdult : Bool) := !natanView || coversSmallLimbOfAdult
abbrev finalMeasure (smallLimb ofDayOldChild : Bool) := smallLimb && ofDayOldChild

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 40).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 21).take 2 = ["ורבי", "נתן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 10).take 11 = ["אבר", "קטן", "דגדול", "ואבר", "גדול", "דקטן", "בן", "יומו", "כי", "הדדי", "נינהו"]) ∧
    (liable false c = true ∧ (liable true c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 45).take 8 = ["שמן", "כדי", "לסוך", "אבר", "קטן", "של", "קטן", "בן"]) ∧
    (finalMeasure s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.LimbOfADayOldChild
