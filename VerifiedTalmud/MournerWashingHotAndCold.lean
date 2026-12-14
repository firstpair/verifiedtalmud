import VerifiedTalmud.Catalog
/-! 13b:7. The first flag marks washing the whole body, the second hot water. The whole body is forbidden in hot or cold water. These are forbidden in hot water and permitted in cold, as the halakha concluding Rav Ḥisda’s statement rules. -/
namespace Talmud.MournerWashingHotAndCold
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "זאת", "אומרת", "אבל", "אסור", "בתכבוסת", "כל", "שבעה", "והלכתא", "אבל", "אסור", "לרחוץ", "כל", "גופו", "בין", "בחמין", "בין", "בצונן", "כל", "שבעה", "אבל", "פניו", "ידיו", "ורגליו", "בחמין", "אסור", "בצונן", "מותר", "אבל", "לסוך", "אפילו", "כל", "שהוא", "אסור", "ואם", "לעבר", "את", "הזוהמא", "מותר"]

abbrev mournerMayWash (wholeBody hot : Bool) := !wholeBody && !hot

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אמר", "רב", "חסדא", "זאת"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 8 = ["אסור", "לרחוץ", "כל", "גופו", "בין", "בחמין", "בין", "בצונן"]) ∧
    (mournerMayWash true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 26).take 4 = ["בחמין", "אסור", "בצונן", "מותר"]) ∧
    (mournerMayWash false false = true ∧ mournerMayWash false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournerWashingHotAndCold
