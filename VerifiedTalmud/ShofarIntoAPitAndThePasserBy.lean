import VerifiedTalmud.Catalog
/-! 27b:1–2. If he heard the sound of the shofar he fulfilled it; if he heard an echo he did not; the flags mark hearing the shofar and hearing only an echo. If he focused his heart he fulfilled it, otherwise not, though both heard; the flags mark hearing and intent. -/
namespace Talmud.ShofarIntoAPitAndThePasserBy
open Catalog

def paragraph1 : List String := ["ניקב", "וסתמו", "אם", "מעכב", "את", "התקיעה", "פסול", "ואם", "לאו", "כשר", "התוקע", "לתוך", "הבור", "או", "לתוך", "הדות", "או", "לתוך", "הפיטס", "אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא"]
def paragraph2 : List String := ["וכן", "מי", "שהיה", "עובר", "אחורי", "בית", "הכנסת", "או", "שהיה", "ביתו", "סמוך", "לבית", "הכנסת", "ושמע", "קול", "שופר", "או", "קול", "מגילה", "אם", "כוון", "לבו", "יצא", "ואם", "לאו", "לא", "יצא", "אע\"פ", "שזה", "שמע", "וזה", "שמע", "זה", "כוון", "לבו", "וזה", "לא", "כוון", "לבו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fulfilled (heardShofar heardEcho : Bool) : Bool := heardShofar && !heardEcho
abbrev passerFulfils (heard intent : Bool) : Bool := heard && intent

theorem textualCase (e : Bool) :
    ((words.drop 19).take 5 = ["אם", "קול", "שופר", "שמע", "יצא"]) ∧
    (fulfilled true false = true ∧ fulfilled false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (i : Bool) :
    ((words.drop 49).take 4 = ["אם", "כוון", "לבו", "יצא"]) ∧
    (passerFulfils true true = true ∧ passerFulfils true false = false ∧ passerFulfils false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ShofarIntoAPitAndThePasserBy
