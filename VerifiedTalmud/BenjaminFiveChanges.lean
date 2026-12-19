import VerifiedTalmud.Catalog
/-! 16a:24. Joseph gives Benjamin five. The explanation on 16b:1 reads the number as a hint about a future descendant. It matches the gift to five royal garments. Only equality of the two counts is tested. -/
namespace Talmud.BenjaminFiveChanges
open Catalog

def words : List String := ["(בראשית", "מה,", "כב)", "לכלם", "נתן", "לאיש", "חליפות", "שמלות", "ולבנימן", "נתן", "חמש", "חליפות", "אפשר", "דבר", "שנצטער", "בו", "אותו", "צדיק"]

def context16bp1 : List String := ["יכשל", "בו", "דאמר", "רבא", "בר", "מחסיא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "בשביל", "משקל", "שני", "סלעים", "מילת", "שהוסיף", "יעקב", "ליוסף", "משאר", "אחיו", "נתגלגל", "הדבר", "וירדו", "אבותינו", "למצרים", "אמר", "רבי", "בנימן", "בר", "יפת", "רמז", "רמז", "לו", "שעתיד", "בן", "לצאת", "ממנו", "שיצא", "מלפני", "המלך", "בחמשה", "לבושי", "מלכות", "שנאמר", "ומרדכי", "יצא", "בלבוש", "מלכות", "תכלת", "וגו'"]
def matchesGift (royalGarments : Nat) := decide (royalGarments = 5)

def inPassage (p : Person) : Bool :=
  if p = «benjamin» then decide ((words.drop 8).take 1 = ["ולבנימן"]) else
  false

theorem textualCase  :
    (inPassage «benjamin» = true ∧
     (words.drop 8).take 4 = ["ולבנימן", "נתן", "חמש", "חליפות"]) ∧
    ((context16bp1.drop 40).take 6 = ["שיצא", "מלפני", "המלך", "בחמשה", "לבושי", "מלכות"] ∧ (matchesGift 5 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «benjamin» = true ∧
     (words.drop 12).take 6 = ["אפשר", "דבר", "שנצטער", "בו", "אותו", "צדיק"]) ∧
    ((context16bp1.drop 40).take 6 = ["שיצא", "מלפני", "המלך", "בחמשה", "לבושי", "מלכות"] ∧ (matchesGift (n+1) = true ↔ n = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [matchesGift]

end Talmud.BenjaminFiveChanges
