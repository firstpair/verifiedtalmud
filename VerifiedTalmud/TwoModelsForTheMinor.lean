import VerifiedTalmud.Catalog
/-! 111a:1–2, 111a:5–6. In Rav Ḥisda’s reconstruction of Rav, a fully acquired or wholly unrelated woman could stay either way. The unresolved release of the other woman breaks the symmetry. Record exemption through the sister relationship and valid levirate union followed by divorce. Exactly one route explains release in each of the proposed states. -/
namespace Talmud.TwoModelsForTheMinor
open Catalog

def paragraph1 : List String := ["תיתיב", "גביה", "ממה", "נפשך", "אי", "קנויה", "היא", "הא", "קנויה", "היא", "ואי", "לאו", "קנויה", "היא", "הא", "נכרית", "בעלמא", "היא"]
def paragraph2 : List String := ["וכי", "תימא", "קטנה", "אמאי", "תמתין", "עד", "שתגדיל", "ותחלוץ", "תיתיב", "גביה", "אי", "קנויה", "היא", "הא", "קנויה", "היא", "אי", "לאו", "קנויה", "היא", "נוכריתא", "בעלמא", "היא", "אם", "כן", "חרשת", "במה", "תיפוק"]
def paragraph5 : List String := ["מת", "בעלה", "של", "חרשת", "קטנה", "יוצאה", "בגט", "וחרשת", "אסורה", "לעולם", "ואם", "בא", "על", "החרשת", "נותן", "לה", "גט", "והותרה"]
def paragraph6 : List String := ["אי", "אמרת", "בשלמא", "חרשת", "קנויה", "ומשויירת", "קטנה", "קנויה", "ואינה", "קנויה", "משום", "הכי", "דכי", "בא", "על", "החרשת", "נותן", "לה", "גט", "והותרה", "דאמרת", "ממה", "נפשך", "אי", "קטנה", "קנויה", "היא", "הא", "נפקא", "משום", "אחות", "אשה", "אי", "לאו", "קנויה", "שפיר", "מיבם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6
def context110bp16 : List String := ["אמר", "רב", "חסדא", "ש\"מ", "קסבר", "רב", "חרשת", "קנויה", "ומשויירת", "קטנה", "קנויה", "ואינה", "קנויה", "דאי", "ס\"ד", "חרשת", "קנויה", "ואינה", "קנויה", "קטנה", "קנויה", "ומשויירת", "חרשת", "אמאי", "כונס", "ומוציאה", "בגט"]
def context111ap3 : List String := ["אמר", "רב", "ששת", "הכי", "נמי", "מיסתברא", "כדקא", "מתרץ", "רב", "חסדא", "אליבא", "דרב"]
def context111ap4 : List String := ["דתניא", "שני", "אחין", "נשואין", "שתי", "אחיות", "יתומות", "קטנה", "וחרשת", "מת", "בעלה", "של", "קטנה", "חרשת", "יוצאה", "בגט", "וקטנה", "תמתין", "עד", "שתגדיל", "ותחלוץ"]
def canRemain (full unrelated : Bool) := full || unrelated
def exits (minorBound : Bool) := (minorBound,!minorBound)
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context110bp16.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav» then decide ((context110bp16.drop 4).take 5 = ["קסבר", "רב", "חרשת", "קנויה", "ומשויירת"]) else
  if p = «rav-sheshet» then decide ((context111ap3.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem oppositeModel (bound : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["הא", "נכרית", "בעלמא", "היא"] ∧
     (words.drop 41).take 5 = ["אם", "כן", "חרשת", "במה", "תיפוק"]) ∧
    (canRemain bound (!bound) = true) := by
  refine ⟨by decide, ?_⟩
  cases bound <;> decide

theorem twoRoutes (bound : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 56).take 8 = ["ואם", "בא", "על", "החרשת", "נותן", "לה", "גט", "והותרה"] ∧
     (words.drop 87).take 9 = ["אי", "קטנה", "קנויה", "היא", "הא", "נפקא", "משום", "אחות", "אשה"]) ∧
    (((context111ap4.drop 1).take 6 = ["שני", "אחין", "נשואין", "שתי", "אחיות", "יתומות"]) ∧ ((exits bound).1 ≠ (exits bound).2 ∧ ((exits bound).1 || (exits bound).2) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases bound <;> decide

end Talmud.TwoModelsForTheMinor
