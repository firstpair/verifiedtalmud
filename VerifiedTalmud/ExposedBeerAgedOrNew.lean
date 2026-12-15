import VerifiedTalmud.Catalog
/-! 31b:5–6. The concern applies where water is strained (so poison may remain in the beer). The first flag marks such a place, the second exposure. Rabbi says aged exposed liquid is permitted, since poison would not let it age (he is cited as א"ר and left unnamed); aged gentile beer is nevertheless forbidden by a decree because of new beer. The first flag marks aged beer, the second the decree. -/
namespace Talmud.ExposedBeerAgedOrNew
open Catalog

def paragraph5 : List String := ["אגילוי", "דמאי", "אילימא", "גילוי", "דנזייתא", "אנן", "נמי", "מגלינן", "ואלא", "דחביתא", "אנן", "נמי", "מגלינן", "לא", "צריכא", "באתרא", "דמצלו", "מיא"]
def paragraph6 : List String := ["אלא", "מעתה", "ישן", "תשתרי", "דא\"ר", "ישן", "מותר", "אין", "מניחו", "ליישן", "החמיץ", "מותר", "אין", "מניחו", "להחמיץ", "גזירה", "ישן", "אטו", "חדש"]

def words : List String := paragraph5 ++ paragraph6
abbrev concern (strainsWater exposed : Bool) : Bool := strainsWater && exposed
abbrev permitted (aged decreeNew : Bool) : Bool := aged && !decreeNew

theorem textualCase (e : Bool) :
    ((words.drop 13).take 5 = ["לא", "צריכא", "באתרא", "דמצלו", "מיא"]) ∧
    (concern true e = e ∧ concern false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    ((words.drop 25).take 12 = ["אין", "מניחו", "ליישן", "החמיץ", "מותר", "אין", "מניחו", "להחמיץ", "גזירה", "ישן", "אטו", "חדש"]) ∧
    (permitted true true = false ∧ permitted a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ExposedBeerAgedOrNew
