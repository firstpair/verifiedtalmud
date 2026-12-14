import VerifiedTalmud.Catalog
/-! 77b:13. The flags record a small limb and a day-old infant. The Gemara proposes and then rejects this way of dividing the opinions. Rabbi Natan’s wording mentions only the small limb. -/
namespace Talmud.OilForSmallLimb
open Catalog

def words : List String := ["לימא", "כתנאי", "שמן", "כדי", "לסוך", "אבר", "קטן", "וקטן", "בן", "יומו", "דברי", "ר'", "שמעון", "בן", "אלעזר", "ר'", "נתן", "אומר", "כדי", "לסוך", "אבר", "קטן", "מאי", "לאו", "בהא", "קמיפלגי", "דר\"ש", "בן", "אלעזר", "סבר", "אבר", "קטן", "של", "קטן", "ור'", "נתן", "סבר", "אבר", "קטן", "דגדול", "או", "אבר", "גדול", "דקטן", "אבל", "אבר", "קטן", "של", "קטן", "בן", "יומו", "לא", "לא", "דכולי", "עלמא", "אבר", "קטן", "דקטן", "בן", "יומו", "לא"]

abbrev shimonMeasure (smallLimb dayOld : Bool) := smallLimb && dayOld
abbrev natanMeasure (smallLimb _dayOld : Bool) := smallLimb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 16).take 1 = ["נתן"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 3).take 7 = ["כדי", "לסוך", "אבר", "קטן", "וקטן", "בן", "יומו"]) ∧
    (shimonMeasure l d = true ↔ l = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence (l d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 16).take 6 = ["נתן", "אומר", "כדי", "לסוך", "אבר", "קטן"]) ∧
    (shimonMeasure l d ≠ natanMeasure l d ↔ l = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

end Talmud.OilForSmallLimb
