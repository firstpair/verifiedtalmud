import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34b:12–13. Let h and z be the built-up measures of Hebron and Zoan. A true second flag marks field crops and a false one pasture for sheep. -/
namespace Talmud.HebronSeventhOfZoan
open Catalog

def paragraph12 : List String := ["אלא", "שהיתה", "מבונה", "על", "אחד", "משבעה", "בצוען", "ואין", "לך", "טרשים", "בכל", "א\"י", "יתר", "מחברון", "(משום)", "דקברי", "בה", "שיכבי", "ואין", "לך", "מעולה", "בכל", "הארצות", "יתר", "מארץ", "מצרים", "שנאמר", "(בראשית", "יג,", "י)", "כגן", "ה'", "כארץ", "מצרים", "ואין", "לך", "מעולה", "בכל", "ארץ", "מצרים", "יתר", "מצוען", "דכתיב", "(ישעיהו", "ל,", "ד)", "כי", "היו", "בצוען", "שריו", "ואפילו", "הכי", "חברון", "מבונה", "אחד", "משבעה", "בצוען"]
def paragraph13 : List String := ["וחברון", "טרשים", "הוי", "והא", "כתיב", "(שמואל", "ב", "טו,", "ז)", "ויהי", "מקץ", "ארבעים", "שנה", "ויאמר", "אבשלום", "אל", "המלך", "אלכה", "נא", "וגו'", "ואמר", "רב", "אויא", "ואיתימא", "רבה", "בר", "בר", "חנן", "שהלך", "להביא", "כבשים", "מחברון", "ותניא", "אילים", "ממואב", "כבשים", "מחברון", "מינה", "איידי", "דקלישא", "ארעא", "עבדה", "רעיא", "ושמן", "קניינא"]

def words : List String := paragraph12 ++ paragraph13
abbrev goodFor (rocky : Bool) (crops : Bool) := if crops then !rocky else rocky

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 79).take 1 = ["אויא"]) else
  if p = «absalom» then decide ((words.drop 71).take 1 = ["אבשלום"]) else
  false

theorem textualCase (h z : Nat) :
    (inPassage «rav-avya» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 52).take 5 = ["חברון", "מבונה", "אחד", "משבעה", "בצוען"]) ∧
    (z = 7*h → 0 < h → h < z) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-avya» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 95).take 7 = ["איידי", "דקלישא", "ארעא", "עבדה", "רעיא", "ושמן", "קניינא"]) ∧
    (goodFor true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HebronSeventhOfZoan
