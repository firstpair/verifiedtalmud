import VerifiedTalmud.Catalog
/-! 47a:16–18. The aligned edition frames this as a challenge to Pappa at 47a:14. Compare two possible grounds for exemption from redemption only, leaving inheritance separate. In the proposed case the father supplies an independent ground. Test whether all maternal assignments then agree. -/
namespace Talmud.WhenTheFathersStatusAlreadySuffices
open Catalog

def paragraph16 : List String := ["תנן", "מי", "שהיו", "לו", "בנים", "ונשא", "אשה", "שלא", "ילדה", "נתגיירה", "מעוברת", "נשתחררה", "מעוברת"]
def paragraph17 : List String := ["וילדה", "היא", "וכהנת", "היא", "ולויה", "היא", "ואשה", "שכבר", "ילדה", "וכן", "מי", "שלא", "שהתה", "אחרי", "בעלה", "ג'", "חדשים", "ונשאת", "וילדה", "ואין", "ידוע", "אם", "בן", "ט'", "לראשון", "אם", "בן", "ז'", "לאחרון", "בכור", "לכהן", "ואינו", "בכור", "לנחלה"]
def paragraph18 : List String := ["מכלל", "דכהונה", "ולויה", "פטורין", "דאיעבר", "ממאן", "אילימא", "דאיעבר", "מכהן", "ולוי", "אי", "הכי", "מאי", "איריא", "כהנת", "ולויה", "אפי'", "בת", "ישראל", "נמי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
def context47ap14 : List String := ["אמר", "רב", "פפא", "דאיעבר", "מעובד", "כוכבים", "ולא", "תימא", "אליבא", "דמאן", "דאמר", "אין", "מזהמין", "את", "הולד", "אלא", "אפילו", "למאן", "דאמר", "מזהמין", "את", "הולד", "לוי", "פסול", "מיקרי"]
abbrev exempt1953 (father mother : Bool) := father || mother
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context47ap14.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 42).take 5 = ["בכור", "לכהן", "ואינו", "בכור", "לנחלה"] ∧
     (words.drop 47).take 4 = ["מכלל", "דכהונה", "ולויה", "פטורין"]) ∧
    (exempt1953 f true ≠ exempt1953 f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 53).take 4 = ["אילימא", "דאיעבר", "מכהן", "ולוי"] ∧
     (words.drop 63).take 4 = ["אפי'", "בת", "ישראל", "נמי"]) ∧
    ((∀ a b, exempt1953 f a = exempt1953 f b) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhenTheFathersStatusAlreadySuffices
