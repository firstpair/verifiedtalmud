import VerifiedTalmud.Catalog
/-! 56b:12. The verse forbids her only if she was not seized; if seized she remains permitted. The flags say the husband is a priest and that she was raped. Since the exception was stated for the Israelite’s wife alone, a priest’s wife stays under the general prohibition: she is forbidden to her husband even if raped. -/
namespace Talmud.PriestsWifeWhoWasSeized
open Catalog

def words : List String := ["אמר", "רבא", "הכל", "היו", "בכלל", "(דברים", "כד,", "ד)", "אחרי", "אשר", "הוטמאה", "כשפרט", "לך", "הכתוב", "גבי", "אשת", "ישראל", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "מכלל", "דאשת", "כהן", "כדקיימא", "קיימא:"]

abbrev forbiddenToHusband (priestsWife raped : Bool) : Bool := !raped || priestsWife

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "הכל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת"]) ∧
    (forbiddenToHusband false false = true ∧ forbiddenToHusband false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["מכלל", "דאשת", "כהן", "כדקיימא"]) ∧
    (forbiddenToHusband true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PriestsWifeWhoWasSeized
