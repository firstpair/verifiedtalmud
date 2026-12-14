import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 107a:9–10. A log is four quarters. Rav Ashi fixed a jug of the same size in Huzal. A barrel stopper, skin or pannier fashioned into a vessel serves. A sack or basket does not, even if it holds water. -/
namespace Talmud.QuarterLogWashingVessel
open Catalog

def paragraph9 : List String := ["אתקין", "רב", "יעקב", "מנהר", "פקוד", "נטלא", "בת", "רביעתא", "אתקין", "רב", "אשי", "בהוצל", "כוזא", "בת", "רביעתא"]
def paragraph10 : List String := ["ואמר", "רבא", "מגופת", "חבית", "שתקנה", "נוטלין", "ממנה", "לידים", "תניא", "נמי", "הכי", "מגופת", "חבית", "שתקנה", "נוטלין", "ממנה", "לידים", "חמת", "וכפישה", "שתקנן", "נוטלין", "מהם", "לידים", "שק", "וקופה", "אע\"פ", "שמקבלים", "אין", "נוטלין", "מהם", "לידים"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayWashFrom (fashionedAsVessel sackOrBasket : Bool) := fashionedAsVessel && !sackOrBasket

def inPassage (p : Person) : Bool :=
  if p = «rav-yaakov-of-nehar-pekod» then decide ((words.drop 2).take 3 = ["יעקב", "מנהר", "פקוד"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 3 = ["אתקין", "רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 15).take 3 = ["ואמר", "רבא", "מגופת"]) else
  false

theorem textualCase (log vessel : Nat) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["נטלא", "בת", "רביעתא"]) ∧
    (log = 4 → 4 * vessel = log → vessel = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f s : Bool) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 6 = ["מגופת", "חבית", "שתקנה", "נוטלין", "ממנה", "לידים"]) ∧
    (mayWashFrom f s = true ↔ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.QuarterLogWashingVessel
