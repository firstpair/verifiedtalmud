import VerifiedTalmud.Catalog
/-! 61b:6–7. The first flag marks an Israelite, the second one who pledges a valuation rather than being valuated. Gentiles may not pledge valuations but “man” includes them as the subject of one. Israelites both vow and bring the nazirite offering; gentiles do not bring it, and “man” would include them only in the vow itself. The flags mark an Israelite and a vow. -/
namespace Talmud.GentileNaziriteWithoutOffering
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רבא", "בשלמא", "גבי", "ערכין", "שנאמר", "(ויקרא", "כז,", "ב)", "בני", "ישראל", "בני", "ישראל", "מעריכין", "ואין", "העובדי", "כוכבים", "מעריכין", "יכול", "לא", "יהו", "נערכין", "ת\"ל", "איש", "[איש]"]
def paragraph7 : List String := ["הכא", "בני", "ישראל", "נוזרין", "ומביאין", "קרבן", "ואין", "העובדי", "כוכבים", "נוזרין", "ומביאין", "קרבן", "יכול", "אף", "לא", "יהו", "נזירין", "כלל", "ת\"ל", "איש"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayValue (israelite asPledger : Bool) := israelite || !asPledger
abbrev bringsOffering (israelite vowed : Bool) := israelite && vowed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["ואין", "העובדי", "כוכבים", "מעריכין"]) ∧
    (mayValue false p = !p ∧ mayValue true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 6 = ["ואין", "העובדי", "כוכבים", "נוזרין", "ומביאין", "קרבן"]) ∧
    (bringsOffering i v = true ↔ i = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases v <;> decide

end Talmud.GentileNaziriteWithoutOffering
