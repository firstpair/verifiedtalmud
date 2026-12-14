import VerifiedTalmud.Catalog
/-! 97a:17–18. A true flag marks offerings of lesser sanctity. This models the reading of the baraita, as stated. The doubled wording fits a reading that exempts both classes. Rava attributes the baraita to the view that offerings of lesser sanctity are exempt as well. -/
namespace Talmud.ScouringLesserOfferings
open Catalog

def paragraph17 : List String := ["אמר", "אביי", "מאי", "אין", "טעונין", "דקאמר", "קדשי", "קדשים", "אבל", "קדשים", "קלים", "טעונין", "רבא", "אמר", "הא", "מני", "ר\"ש", "היא", "דאמר", "קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה"]
def paragraph18 : List String := ["בשלמא", "לרבא", "היינו", "דקתני", "או", "קדשי", "קדשים", "וקדשים", "קלים", "אלא", "לאביי", "תרתי", "למה", "לי"]

def words : List String := paragraph17 ++ paragraph18
abbrev exemptAbaye (lesser : Bool) := !lesser
abbrev exemptRava (lesser : Bool) := true
abbrev wordingFits (f : Bool → Bool) := f true && f false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["קדשי", "קדשים", "אבל", "קדשים", "קלים", "טעונין"]) ∧
    (exemptAbaye l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 5 = ["אלא", "לאביי", "תרתי", "למה", "לי"]) ∧
    (wordingFits exemptRava = true ∧ wordingFits exemptAbaye = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScouringLesserOfferings
