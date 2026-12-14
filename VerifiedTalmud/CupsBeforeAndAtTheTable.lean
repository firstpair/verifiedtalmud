import VerifiedTalmud.Catalog
/-! 110b:12–14. Rav Nahman in Rav’s name. The first flag marks more cups before the table than at it, the second a cup after the table is removed. Rav Mesharshiya: all agree they do not, as in the incident of Rabba bar Nahmani. -/
namespace Talmud.CupsBeforeAndAtTheTable
open Catalog

def paragraph12 : List String := ["אמר", "רב", "נחמן", "אמר", "רב", "תרי", "קמא", "תכא", "וחד", "אתכא", "מצטרפי", "חד", "מקמי", "תכא", "ותרי", "אתכא", "לא", "מצטרפין"]
def paragraph13 : List String := ["מתקיף", "לה", "רב", "משרשיא", "אטו", "אנן", "לתקוני", "תכא", "קא", "בעינן", "לתקוני", "גברא", "בעינן", "וגברא", "קא", "מיתקן", "וקאי"]
def paragraph14 : List String := ["(אלא", "א\"ר", "משרשיא)", "דכולי", "עלמא", "תרי", "אתכא", "וחד", "לבתר", "תכא", "לא", "מצטרפי", "ההיא", "מעשה", "דרבה", "בר", "נחמני"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev combine (moreBeforeTable afterTable : Bool) := moreBeforeTable && !afterTable

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 21).take 1 = ["משרשיא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 49).take 3 = ["דרבה", "בר", "נחמני"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 6 = ["תרי", "קמא", "תכא", "וחד", "אתכא", "מצטרפי"]) ∧
    (combine true false = true ∧ combine false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 40).take 7 = ["תרי", "אתכא", "וחד", "לבתר", "תכא", "לא", "מצטרפי"]) ∧
    (combine m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CupsBeforeAndAtTheTable
