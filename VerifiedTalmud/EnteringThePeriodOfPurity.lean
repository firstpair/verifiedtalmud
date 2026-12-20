import VerifiedTalmud.Catalog
/-! 11a:13. Use the two stated accounts of ritual classification following childbirth. In the two-source account require evidence that the former flow ended. Compare the one-source rule in which reaching the boundary suffices. These are textual premises only. At the transition the one-source view attributed here to Beit Shammai makes the determination insensitive to information about cessation. Test exactly when that information is decisive. -/
namespace Talmud.EnteringThePeriodOfPurity
open Catalog

def words : List String := ["והיושבת", "על", "דם", "טוהר", "קס\"ד", "מבקשת", "לישב", "על", "דם", "טוהר"]
def context11ap14 : List String := ["הניחא", "לרב", "דאמר", "מעין", "אחד", "הוא", "התורה", "טמאתו", "והתורה", "טהרתו", "שפיר"]
def context11ap15 : List String := ["אלא", "ללוי", "דאמר", "שני", "מעינות", "הם", "תבדוק", "דילמא", "אכתי", "לא", "פסק", "ההוא", "מעין", "טמא", "אמר", "לך", "לוי", "הא", "מני"]
def context11bp1 : List String := ["בית", "שמאי", "היא", "דאמרי", "מעין", "אחד", "הוא", "וסתם", "לן", "תנא", "כב\"ש", "סתם", "ואחר", "כך", "מחלוקת", "הוא", "וכל", "סתם", "ואח\"כ", "מחלוקת", "אין", "הלכה", "כסתם"]


def changeEstablished (twoSources dateReached firstEnded : Bool) :=
  dateReached && (!twoSources || firstEnded)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context11ap14.drop 1).take 5 = ["לרב", "דאמר", "מעין", "אחד", "הוא"]) else
  if p = «levi-b-sisi» then decide ((context11ap15.drop 1).take 5 = ["ללוי", "דאמר", "שני", "מעינות", "הם"]) else
  false

theorem transition (d e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 4).take 6 = ["קס\"ד", "מבקשת", "לישב", "על", "דם", "טוהר"]) ∧
    (changeEstablished true d e ≠ changeEstablished false d e ↔ d = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

theorem attribution (t : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (context11bp1.drop 0).take 7 = ["בית", "שמאי", "היא", "דאמרי", "מעין", "אחד", "הוא"] ∧
     (words.drop 0).take 4 = ["והיושבת", "על", "דם", "טוהר"]) ∧
    (changeEstablished t true false ≠ changeEstablished t true true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.EnteringThePeriodOfPurity
