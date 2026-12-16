import VerifiedTalmud.Catalog
/-! 9b:10. The first two entries are independent of the disputed interpretation of the final phrase. One understands rouge on the face and the alternative describes grooming below. The variant replaces the third entry in this comparison. -/
namespace Talmud.TwoReadingsOfTheCosmeticList
open Catalog

def words : List String := ["ועושה", "אשה", "תכשיטיה:", "ת\"ר", "אלו", "הן", "תכשיטי", "נשים", "כוחלת", "ופוקסת", "ומעבירה", "(סרק)", "על", "פניה", "ואיכא", "דאמרי", "מעברת", "סרק", "על", "פניה", "של", "מטה"]

abbrev treatments730 (alternate : Bool) := ["eye paint", "hair removal", if alternate then "lower grooming" else "rouge"]

theorem textualCase (a : Bool) :
    ((words.drop 8).take 2 = ["כוחלת", "ופוקסת"]) ∧
    ((treatments730 a).take 2 = ["eye paint", "hair removal"]) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 10).take 12 = ["ומעבירה", "(סרק)", "על", "פניה", "ואיכא", "דאמרי", "מעברת", "סרק", "על", "פניה", "של", "מטה"]) ∧
    ((treatments730 false).drop 2 = ["rouge"] ∧ (treatments730 true).drop 2 = ["lower grooming"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheCosmeticList
