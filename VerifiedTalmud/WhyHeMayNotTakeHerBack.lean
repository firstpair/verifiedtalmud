import VerifiedTalmud.Catalog
/-! 46a:4–6. The husband might claim the divorce was mistaken once she has remarried and the charge has proved false. Only a vow known to many bars remarriage. -/
namespace Talmud.WhyHeMayNotTakeHerBack
open Catalog

def paragraph4 : List String := ["תניא", "כלישנא", "קמא", "א\"ר", "מאיר", "מפני", "מה", "אמרו", "המוציא", "את", "אשתו", "משום", "שם", "רע", "לא", "יחזיר", "ומשום", "נדר", "לא", "יחזיר", "שמא", "תלך", "ותנשא", "לאחר", "ונמצאו", "דברים", "בדאין", "ויאמר", "אילו", "הייתי", "יודע", "שכן", "הוא", "אפי'", "אם", "היו", "נותנים", "לי", "מאה", "מנה", "לא", "הייתי", "מגרשה", "ונמצא", "גט", "בטל", "ובניה", "ממזרין", "לפיכך", "אומרים", "לו", "הוי", "יודע", "שהמוציא", "את", "אשתו", "משום", "שם", "רע", "לא", "יחזיר", "ומשום", "נדר", "לא", "יחזיר"]
def paragraph5 : List String := ["תניא", "כלישנא", "בתרא", "אמר", "רבי", "אלעזר", "ברבי", "יוסי", "מפני", "מה", "אמרו", "המוציא", "את", "אשתו", "משום", "שם", "רע", "לא", "יחזיר", "ומשום", "נדר", "לא", "יחזיר", "שלא", "יהו", "בנות", "ישראל", "פרוצות", "בעריות", "ובנדרים", "לפיכך", "אומרים", "לו", "אמור", "לה", "הוי", "יודעת", "שמשום", "שם", "רע", "אני", "מוציאך", "ומשום", "נדר", "אני", "מוציאך:"]
def paragraph6 : List String := ["רבי", "יהודה", "אומר", "כל", "נדר", "שידעו", "בו", "רבים", "לא", "יחזיר", "ושלא", "ידעו", "בו", "רבים", "יחזיר:", "אמר", "רבי", "יהושע", "בן", "לוי", "מ\"ט", "דר'", "יהודה", "דכתיב", "(יהושע", "ט,", "יח)", "ולא", "הכום", "בני", "ישראל", "כי", "נשבעו", "להם", "נשיאי", "העדה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev getUndermined (remarried claimFalse : Bool) := remarried && claimFalse
abbrev mayRemarry (vowKnownToMany divorcedForVow : Bool) := !(vowKnownToMany && divorcedForVow)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["מאיר"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 70).take 3 = ["אלעזר", "ברבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 111).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 128).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 20).take 7 = ["שמא", "תלך", "ותנשא", "לאחר", "ונמצאו", "דברים", "בדאין"]) ∧
    (getUndermined r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 114).take 12 = ["כל", "נדר", "שידעו", "בו", "רבים", "לא", "יחזיר", "ושלא", "ידעו", "בו", "רבים", "יחזיר:"]) ∧
    (mayRemarry false d = true ∧ mayRemarry true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhyHeMayNotTakeHerBack
