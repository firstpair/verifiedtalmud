import VerifiedTalmud.Catalog
/-! 36a:8–9. Place the three limits on one evening. Sunset is assumed earlier than the emptying of the market, and that earlier than bedtime. True means the law follows Rabbi Yaakov. Rav Naḥman gives the first version; Rav Ḥisda and Rabba bar Rav Huna prayed in tefillin in the evening. -/
namespace Talmud.TefillinUntilWhen
open Catalog

def paragraph8 : List String := ["ועד", "מתי", "מניחן", "עד", "שתשקע", "החמה", "רבי", "יעקב", "אומר", "עד", "שתכלה", "רגל", "מן", "השוק", "וחכמים", "אומרים", "עד", "זמן", "שינה", "ומודים", "חכמים", "לר'", "יעקב", "שאם", "חלצן", "לצאת", "לבית", "הכסא", "או", "ליכנס", "לבית", "המרחץ", "ושקעה", "חמה", "שוב", "אינו", "חוזר", "ומניחן"]
def paragraph9 : List String := ["אמר", "רב", "נחמן", "הלכה", "כרבי", "יעקב", "רב", "חסדא", "ורבה", "בר", "רב", "הונא", "מצלו", "בהו", "באורתא", "איכא", "דאמרי", "אין", "הלכה", "כר'", "יעקב"]

def words : List String := paragraph8 ++ paragraph9
abbrev versionsConflict (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 40).take 1 = ["נחמן"]) else
  if p = «rav-chisda» then decide ((words.drop 45).take 1 = ["חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 46).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (sunset market bed : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 9).take 5 = ["עד", "שתכלה", "רגל", "מן", "השוק"] ∧
     (words.drop 16).take 3 = ["עד", "זמן", "שינה"]) ∧
    (sunset < market → market < bed → sunset < bed) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 53).take 4 = ["איכא", "דאמרי", "אין", "הלכה"]) ∧
    (versionsConflict a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TefillinUntilWhen
