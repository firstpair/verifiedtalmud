import VerifiedTalmud.Catalog
/-! 110b:9, 110b:10, 110b:11. Model only these arrangements of two brothers with sisters or with unrelated wives. The first coordinate marks entry into marriage with the widow and the second the possible subsequent release by divorce in the comparison. Under the rule cited in the objection for these husbands, a later loss prevents the stated divorce. With unrelated wives this rules out the proposed later change. In the second objection apply the same chronology to the wives. Requiring unrelated wives and the possibility of later divorce isolates the initial-status case in which the text prescribes entering marriage only. -/
namespace Talmud.ASecondObjectionToRabba
open Catalog

def paragraph9 : List String := ["אלא", "איבעי", "לך", "לאותביה", "מהא", "שני", "אחין", "חרשין", "נשואין", "שתי", "אחיות", "פקחות", "או", "שתי", "אחיות", "חרשות", "או", "שתי", "אחיות", "אחת", "פקחת", "ואחת", "חרשת", "וכן", "שתי", "אחיות", "חרשות", "נשואות", "לשני", "אחין", "פקחין", "או", "לשני", "אחין", "חרשין", "או", "לשני", "אחין", "אחד", "פקח", "ואחד", "חרש", "הרי", "אלו", "פטורות", "מן", "החליצה", "ומן", "הייבום", "ואם", "היו", "נכריות", "יכנוסו", "ואם", "רצו", "להוציא", "יוציאו"]
def paragraph10 : List String := ["היכי", "דמי", "אילימא", "בפקחים", "ולבסוף", "נתחרשו", "מי", "מצי", "מפקי", "והתנן", "נשתטית", "לא", "יוציא", "נתחרש", "הוא", "או", "נשתטה", "לא", "יוציא", "עולמית"]
def paragraph11 : List String := ["אלא", "לאו", "אחרשין", "מעיקרא", "ומדהן", "חרשין", "מעיקרא", "אינהו", "נמי", "חרשות", "מעיקרא", "וקתני", "אם", "היו", "נכריות", "יכנוסו", "יכנוסו", "אין", "יחלצו", "לא", "תיובתא", "דרבה", "תיובתא:"]
def context110bp8 : List String := ["כי", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "מ\"ט", "תותביה", "מהא", "דיכול", "לשנויי", "לך", "אחיות", "חרשות", "מעיקרא", "נכריות", "פקחות", "ואח\"כ", "נתחרשו"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11

def assessment (sisters later : Bool) := (!sisters, !sisters && !later)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context110bp8.drop 3).take 2 = ["דרב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 97).take 2 = ["תיובתא", "דרבה"]) else
  false

theorem differentMarriages (sisters : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 42).take 11 = ["הרי", "אלו", "פטורות", "מן", "החליצה", "ומן", "הייבום", "ואם", "היו", "נכריות", "יכנוסו"]) ∧
    ((assessment sisters false).1 = true ↔ sisters = false) := by
  refine ⟨by decide, ?_⟩
  cases sisters <;> decide

theorem whenCapacityChanged (later : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (context110bp8.drop 15).take 4 = ["נכריות", "פקחות", "ואח\"כ", "נתחרשו"] ∧
     (words.drop 59).take 7 = ["אילימא", "בפקחים", "ולבסוף", "נתחרשו", "מי", "מצי", "מפקי"]) ∧
    ((assessment false later).2 = true ↔ later = false) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem conclusionAgainstRabba (s l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 93).take 4 = ["יכנוסו", "אין", "יחלצו", "לא"]) ∧
    ((assessment s l).2 = true ↔ s = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.ASecondObjectionToRabba
