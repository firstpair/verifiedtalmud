import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55a:8–10. The flag records Rav’s reading of the verse, that Heaven lets the nations slip. Rava bar Rav Yitzḥak is taken as the Rava bar Yitzḥak of the catalog. An opening counts as one measure and active help as two. -/
namespace Talmud.RainAfterAnIdolsDemand
open Catalog

def paragraph8 : List String := ["א\"ל", "רבא", "בר", "רב", "יצחק", "לרב", "יהודה", "האיכא", "בית", "עבודת", "כוכבים", "באתרין", "דכי", "מצטריך", "עלמא", "למטרא", "מתחזי", "להו", "בחלמא", "ואמר", "להו", "שחטו", "לי", "גברא", "ואייתי", "מטרא", "שחטו", "לה", "גברא", "ואתי", "מטרא"]
def paragraph9 : List String := ["א\"ל", "השתא", "אי", "הוי", "שכיבנא", "לא", "אמרי", "לכו", "הא", "מלתא", "דאמר", "רב", "מאי", "דכתיב", "(דברים", "ד,", "יט)", "אשר", "חלק", "ה'", "אלהיך", "אותם", "לכל", "העמים", "מלמד", "שהחליקן", "בדברים", "כדי", "לטורדן", "מן", "העולם"]
def paragraph10 : List String := ["והיינו", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(משלי", "ג,", "לד)", "אם", "ללצים", "הוא", "יליץ", "ולענוים", "יתן", "חן", "בא", "לטמא", "פותחין", "לו", "בא", "לטהר", "מסייעין", "אותו:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev provesPower (deceptionPermitted : Bool) := !deceptionPermitted
abbrev help (comesToPurify : Bool) : Nat := if comesToPurify then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava-b-yitzhak» then decide ((words.drop 1).take 4 = ["רבא", "בר", "רב", "יצחק"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["לרב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 41).take 3 = ["דאמר", "רב", "מאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 64).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 55).take 7 = ["מלמד", "שהחליקן", "בדברים", "כדי", "לטורדן", "מן", "העולם"]) ∧
    (provesPower d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 78).take 7 = ["בא", "לטמא", "פותחין", "לו", "בא", "לטהר", "מסייעין"]) ∧
    (help true > help false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainAfterAnIdolsDemand
