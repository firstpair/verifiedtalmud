import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.JonahAndTheNextExample
/-! 98a:10, 98a:11. Compare the three words with Sanhedrin 89a. The given name and “son of” agree. The spelling in Yevamot lacks the internal yod of the other form. Use Ravina’s restriction of the two calls to one subject. Additional calls on other matters need not affect the restricted count. No number of such calls is asserted. -/
namespace Talmud.TheScopeOfJonahsSecondCall
open Catalog

def paragraph10 : List String := ["אמר", "מר", "ויהי", "דבר", "ה'", "אל", "יונה", "שנית", "לאמר", "שנית", "דברה", "עמו", "שכינה", "שלישית", "לא", "דברה", "עמו", "והא", "כתיב", "(מלכים", "ב", "יד,", "כה)", "הוא", "השיב", "[את]", "גבול", "ישראל", "מלבא", "חמת", "עד", "ים", "הערבה", "כדבר", "ה'", "אשר", "דבר", "ביד", "עבדו", "יונה", "בן", "אמתי", "הנביא"]
def paragraph11 : List String := ["אמר", "רבינא", "על", "עסקי", "נינוה", "קאמר", "רב", "נחמן", "בר", "יצחק", "אמר", "הכי", "קאמר", "כדבר", "ה'", "אשר", "דבר", "ביד", "עבדו", "הנביא", "כשם", "שנהפך", "לנינוה", "מרעה", "לטובה", "כך", "בימי", "ירבעם", "בן", "יואש", "נהפך", "להם", "לישראל", "מרעה", "לטובה"]
def words : List String := paragraph10 ++ paragraph11

def firstSpelling := JonahAndTheNextExample.name
def here := (paragraph10.drop 39).take 3
def total (other : Nat) := 2 + other

def inPassage (p : Person) : Bool :=
  if p = «jonah» then decide ((words.drop 38).take 2 = ["עבדו", "יונה"]) else
  if p = «amittai-father-of-jonah» then decide ((words.drop 40).take 2 = ["בן", "אמתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 43).take 2 = ["אמר", "רבינא"]) else
  false

theorem spellingOfAmittai :
    (inPassage «jonah» = true ∧
     inPassage «amittai-father-of-jonah» = true ∧
     (words.drop 2).take 7 = ["ויהי", "דבר", "ה'", "אל", "יונה", "שנית", "לאמר"] ∧
     (words.drop 38).take 5 = ["עבדו", "יונה", "בן", "אמתי", "הנביא"]) ∧
    (here.take 2 = firstSpelling.take 2 ∧ here.drop 2 = ["אמתי"] ∧ firstSpelling.drop 2 = ["אמיתי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem restrictingTheCount (n : Nat) :
    (inPassage «jonah» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 43).take 6 = ["אמר", "רבינא", "על", "עסקי", "נינוה", "קאמר"]) ∧
    ((total n = 2 ↔ n = 0) ∧ (3 ≤ total n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.TheScopeOfJonahsSecondCall
