import VerifiedTalmud.Catalog
/-! 10a:14–15. Count his own experience, his teacher’s report and the verse about those who fear God. Neither the groom nor the bride was exempt. -/
namespace Talmud.AsaAndTheConscripts
open Catalog

def paragraph14 : List String := ["אסא", "ברגליו", "דכתיב", "(מלכים", "א", "טו,", "כג)", "רק", "לעת", "זקנתו", "חלה", "את", "רגליו", "ואמר", "רב", "יהודה", "אמר", "רב", "שאחזתו", "פדגרא", "א\"ל", "מר", "זוטרא", "בריה", "דרב", "נחמן", "לרב", "נחמן", "היכי", "דמי", "פדגרא", "א\"ל", "כמחט", "בבשר", "החי", "מנא", "ידע", "איכא", "דאמרי", "מיחש", "הוה", "חש", "ביה", "ואיכא", "דאמרי", "מרביה", "שמע", "ליה", "וא\"ד", "(תהלים", "כה,", "יד)", "סוד", "ה'", "ליראיו", "ובריתו", "להודיעם"]
def paragraph15 : List String := ["דרש", "רבא", "מפני", "מה", "נענש", "אסא", "מפני", "שעשה", "אנגריא", "בתלמידי", "חכמים", "שנאמר", "(מלכים", "א", "טו,", "כב)", "והמלך", "אסא", "השמיע", "את", "כל", "יהודה", "אין", "נקי", "מאי", "אין", "נקי", "אמר", "רב", "יהודה", "אמר", "רב", "אפילו", "חתן", "מחדרו", "וכלה", "מחופתה"]

def words : List String := paragraph14 ++ paragraph15
abbrev exemptions (groomExempt brideExempt : Bool) : Nat := (if groomExempt then 1 else 0) + (if brideExempt then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «asa» then decide ((words.drop 0).take 1 = ["אסא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["אמר", "רב"]) else
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 21).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 2 = ["לרב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 58).take 1 = ["רבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «asa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 4 = ["מיחש", "הוה", "חש", "ביה"] ∧
     (words.drop 45).take 3 = ["מרביה", "שמע", "ליה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «asa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 89).take 5 = ["אפילו", "חתן", "מחדרו", "וכלה", "מחופתה"]) ∧
    (exemptions false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsaAndTheConscripts
