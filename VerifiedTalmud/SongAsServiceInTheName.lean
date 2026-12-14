import VerifiedTalmud.Catalog
/-! 11a:9–11. The objection proposes the Priestly Benediction. The answer is that the verse lists blessing beside serving, so the blessing is not itself called service. The verse speaks of serving with joy and with goodness of heart. Words of Torah gladden the heart but are not called good. -/
namespace Talmud.SongAsServiceInTheName
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מנין", "לעיקר", "שירה", "מן", "התורה", "שנאמר", "(דברים", "יח,", "ז)", "ושרת", "בשם", "ה'", "אלהיו", "איזהו", "שירות", "שבשם", "הוי", "אומר", "זה", "שירה"]
def paragraph10 : List String := ["ואימא", "נשיאות", "כפים", "מדכתיב", "(דברים", "י,", "ח)", "לשרתו", "ולברך", "בשמו", "מכלל", "דברכת", "כהנים", "לאו", "שירות", "היא"]
def paragraph11 : List String := ["רב", "מתנה", "אמר", "מהכא", "(דברים", "כח,", "מז)", "תחת", "אשר", "לא", "עבדת", "את", "ה'", "אלהיך", "בשמחה", "ובטוב", "לבב", "איזו", "היא", "עבודה", "שבשמחה", "ובטוב", "לבב", "הוי", "אומר", "זה", "שירה", "ואימא", "דברי", "תורה", "דכתיב", "(תהלים", "יט,", "ט)", "פקודי", "ה'", "ישרים", "משמחי", "לב", "משמחי", "לב", "איקרי", "טוב", "לא", "איקרי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev meansSong (serviceInName blessingIsService : Bool) := serviceInName && !blessingIsService
abbrev joyfulService (joy goodHeart : Bool) := joy && goodHeart

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["אמר", "שמואל", "מנין"]) else
  if p = «rav-matenah» then decide ((words.drop 41).take 3 = ["רב", "מתנה", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 18).take 7 = ["איזהו", "שירות", "שבשם", "הוי", "אומר", "זה", "שירה"]) ∧
    (meansSong true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (j g : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 58).take 10 = ["איזו", "היא", "עבודה", "שבשמחה", "ובטוב", "לבב", "הוי", "אומר", "זה", "שירה"]) ∧
    (joyfulService j g = true ↔ (j = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases g <;> decide

end Talmud.SongAsServiceInTheName
