import VerifiedTalmud.Catalog
/-! 38b:4–5. Encode the first objection and its repetition as false, and the third group’s deference as true. Read the groups in narrative order as reported by Rav Yehuda. -/
namespace Talmud.AngelicConsultations
open Catalog

def paragraph4 : List String := ["(שע\"ה", "בסו\"ף", "ארמ\"י", "סימן)", "אמר", "רב", "יהודה", "א\"ר", "בשעה", "שבקש", "הקב\"ה", "לבראות", "את", "האדם", "ברא", "כת", "אחת", "של", "מלאכי", "השרת", "אמר", "להם", "רצונכם", "נעשה", "אדם", "בצלמנו", "אמרו", "לפניו", "רבש\"ע", "מה", "מעשיו", "אמר", "להן", "כך", "וכך", "מעשיו"]
def paragraph5 : List String := ["אמרו", "לפניו", "רבש\"ע", "(תהלים", "ח,", "ה)", "מה", "אנוש", "כי", "תזכרנו", "ובן", "אדם", "כי", "תפקדנו", "הושיט", "אצבעו", "קטנה", "ביניהן", "ושרפם", "וכן", "כת", "שניה", "כת", "שלישית", "אמרו", "לפניו", "רבש\"ע", "ראשונים", "שאמרו", "לפניך", "מה", "הועילו", "כל", "העולם", "כולו", "שלך", "הוא", "כל", "מה", "שאתה", "רוצה", "לעשות", "בעולמך", "עשה"]

def words : List String := paragraph4 ++ paragraph5
abbrev response := [false,false,true]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 5 = ["כת", "אחת", "של", "מלאכי", "השרת"] ∧
     (words.drop 55).take 5 = ["וכן", "כת", "שניה", "כת", "שלישית"]) ∧
    (response.count false = 2 ∧ response.count true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 63).take 5 = ["ראשונים", "שאמרו", "לפניך", "מה", "הועילו"]) ∧
    (response.takeWhile (fun x => !x) = [false,false] ∧ response.drop 2 = [true]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AngelicConsultations
