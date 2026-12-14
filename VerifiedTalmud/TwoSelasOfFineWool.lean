import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:1. Count twelve sons and remove Joseph. The extra wool weighed two sela. Both numbers are five: the five changes of clothing and the five royal garments. -/
namespace Talmud.TwoSelasOfFineWool
open Catalog

def words : List String := ["יכשל", "בו", "דאמר", "רבא", "בר", "מחסיא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "בשביל", "משקל", "שני", "סלעים", "מילת", "שהוסיף", "יעקב", "ליוסף", "משאר", "אחיו", "נתגלגל", "הדבר", "וירדו", "אבותינו", "למצרים", "אמר", "רבי", "בנימן", "בר", "יפת", "רמז", "רמז", "לו", "שעתיד", "בן", "לצאת", "ממנו", "שיצא", "מלפני", "המלך", "בחמשה", "לבושי", "מלכות", "שנאמר", "ומרדכי", "יצא", "בלבוש", "מלכות", "תכלת", "וגו'"]

def inPassage (p : Person) : Bool :=
  if p = «rava-b-mehasya» then decide ((words.drop 3).take 3 = ["רבא", "בר", "מחסיא"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 8).take 3 = ["חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["גוריא", "אמר", "רב"]) else
  if p = «jacob» then decide ((words.drop 19).take 1 = ["יעקב"]) else
  if p = «joseph» then decide ((words.drop 20).take 1 = ["ליוסף"]) else
  if p = «rebbi-benjamin-bar-jephet» then decide ((words.drop 30).take 3 = ["בנימן", "בר", "יפת"]) else
  if p = «mordekhai» then decide ((words.drop 47).take 1 = ["ומרדכי"]) else
  false

theorem textualCase (sons : Nat) :
    (inPassage «rava-b-mehasya» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «jacob» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 13).take 5 = ["בשביל", "משקל", "שני", "סלעים", "מילת"]) ∧
    (sons = 12 → sons - 1 = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (given royal : Nat) :
    (inPassage «rava-b-mehasya» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «jacob» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 43).take 3 = ["בחמשה", "לבושי", "מלכות"]) ∧
    (given = 5 → royal = 5 → given = royal) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoSelasOfFineWool
