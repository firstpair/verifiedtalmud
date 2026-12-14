import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 114b:8–9. Count the two brothers and the two sisters. Rav Shemaya supplies a decree as the only ground. -/
namespace Talmud.DeafBrotherAndSisters
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "תא", "שמע", "שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואין", "לשתי", "אחיות", "אחת", "פקחת", "ואחת", "חרשת", "מת", "חרש", "בעל", "חרשת", "מה", "יעשה", "פקח", "בעל", "פקחת", "תצא", "משום", "אחות", "אשתו", "מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "חרש", "בעל", "חרשת", "מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "אסורה", "לעולם"]
def paragraph9 : List String := ["והא", "הכא", "דלאו", "איסורא", "דידה", "איכא", "ולאו", "איסורא", "דידיה", "איכא", "וקתני", "מוציא", "את", "אשתו", "בגט", "אמר", "רב", "שמעיה", "גזירה", "משום", "התרת", "יבמה", "לשוק:"]

def words : List String := paragraph8 ++ paragraph9
abbrev divorceRequired (herProhibition hisProhibition decree : Bool) := herProhibition || hisProhibition || decree

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-shemaya» then decide ((words.drop 62).take 3 = ["אמר", "רב", "שמעיה"]) else
  false

theorem textualCase (b s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 4).take 9 = ["שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואין", "לשתי", "אחיות"]) ∧
    (b = 2 → s = 2 → b + s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 65).take 5 = ["גזירה", "משום", "התרת", "יבמה", "לשוק:"]) ∧
    (divorceRequired false false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeafBrotherAndSisters
