import VerifiedTalmud.Catalog
/-! 27a:1–3. Keep the two problems separate. Immediate recovery or a recognized case addresses identity. For the found documents the writer may have changed course, so the stated instruction to deliver is another requirement. Apply Rabba’s distinction together with the immediately following qualification about proven duplicate names in one town. In this branch assume neither prompt recovery nor a recognized container. -/
namespace Talmud.RecoveryOfALostWrit
open Catalog

def paragraph1 : List String := ["מתני׳", "המביא", "גט", "ואבד", "הימנו", "מצאו", "לאלתר", "כשר", "ואם", "לאו", "פסול", "מצאו", "בחפיסה", "או", "בדלוסקמא", "אם", "מכירו", "כשר:"]
def paragraph2 : List String := ["גמ׳", "ורמינהו", "מצא", "גיטי", "נשים", "ושחרורי", "עבדים", "דייתיקי", "מתנות", "ושוברין", "הרי", "זה", "לא", "יחזיר", "שאני", "אומר", "כתובין", "היו", "ונמלך", "עליהן", "שלא", "ליתנן", "הא", "אמר", "תנו", "נותנין", "ואפי'", "לזמן", "מרובה"]
def paragraph3 : List String := ["אמר", "רבה", "לא", "קשיא", "כאן", "במקום", "שהשיירות", "מצויות", "כאן", "במקום", "שאין", "השיירות", "מצויות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context27ap3 : List String := ["אמר", "רבה", "לא", "קשיא", "כאן", "במקום", "שהשיירות", "מצויות", "כאן", "במקום", "שאין", "השיירות", "מצויות"]
def context27ap4 : List String := ["ואפילו", "במקום", "שהשיירות", "מצויות", "והוא", "שהוחזקו", "שני", "יוסף", "בן", "שמעון", "בעיר", "אחת"]
def identifiable (prompt bag traffic duplicates : Bool) :=
  prompt || bag || !(traffic && duplicates)
def returnable (instruction identified : Bool) := instruction && identified
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context27ap3.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (i b t d p : Bool) :
    ((words.drop 5).take 3 = ["מצאו", "לאלתר", "כשר"] ∧
     (words.drop 15).take 3 = ["אם", "מכירו", "כשר:"] ∧
     (words.drop 34).take 4 = ["כתובין", "היו", "ונמלך", "עליהן"] ∧
     (words.drop 40).take 4 = ["הא", "אמר", "תנו", "נותנין"]) ∧
    (returnable i (identifiable true b t d) = i ∧ returnable false (identifiable p true t d) = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> cases t <;> cases d <;> cases p <;> decide

theorem consequence (t d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 52).take 3 = ["במקום", "שהשיירות", "מצויות"] ∧
     (words.drop 56).take 4 = ["במקום", "שאין", "השיירות", "מצויות"]) ∧
    (((context27ap4.drop 4).take 8 = ["והוא", "שהוחזקו", "שני", "יוסף", "בן", "שמעון", "בעיר", "אחת"]) ∧ (identifiable false false t d = false ↔ t = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.RecoveryOfALostWrit
