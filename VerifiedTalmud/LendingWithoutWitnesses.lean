import VerifiedTalmud.Catalog
/-! 75b:10–11. He places a stumbling block before the borrower. Reish Lakish adds that he brings a curse on himself. He asked for witnesses and a written document. Ravina, a contemporary of Rav Ashi, is taken as the first of that name. -/
namespace Talmud.LendingWithoutWitnesses
open Catalog

def paragraph10 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כל", "מי", "שיש", "לו", "מעות", "ומלוה", "אותן", "שלא", "בעדים", "עובר", "משום", "ולפני", "עור", "לא", "תתן", "מכשול", "וריש", "לקיש", "אמר", "גורם", "קללה", "לעצמו", "שנאמ'", "(תהלים", "לא,", "יט)", "תאלמנה", "שפתי", "שקר", "הדוברות", "על", "צדיק", "עתק"]
def paragraph11 : List String := ["אמרו", "ליה", "רבנן", "לרב", "אשי", "קא", "מקיים", "רבינא", "כל", "מה", "דאמור", "רבנן", "שלח", "ליה", "בהדי", "פניא", "דמעלי", "שבתא", "לישדר", "לי", "מר", "עשרה", "זוזי", "דאתרמי", "לי", "קטינא", "דארעא", "למזבן", "שלח", "ליה", "ניתי", "מר", "סהדי", "ונכתב", "כתבא", "שלח", "ליה", "אפילו", "אנא", "נמי", "שלח", "ליה", "כל", "שכן", "מר", "דטריד", "בגירסיה", "משתלי", "וגורם", "קללה", "לעצמי"]

def words : List String := paragraph10 ++ paragraph11
abbrev transgresses (hasMoney withoutWitnesses : Bool) := hasMoney && withoutWitnesses
abbrev lendsProperly (witnesses document : Bool) := witnesses && document

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 2 = ["וריש", "לקיש"]) else
  if p = «rav-ashi» then decide ((words.drop 41).take 2 = ["לרב", "אשי"]) else
  if p = «ravina-(i)» then decide ((words.drop 44).take 2 = ["מקיים", "רבינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 4 = ["ומלוה", "אותן", "שלא", "בעדים"]) ∧
    (transgresses true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 68).take 5 = ["ניתי", "מר", "סהדי", "ונכתב", "כתבא"]) ∧
    (lendsProperly w d = true ↔ (w = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.LendingWithoutWitnesses
