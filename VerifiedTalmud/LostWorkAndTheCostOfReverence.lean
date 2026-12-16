import VerifiedTalmud.Catalog
/-! 33a:2–3. Standing can interrupt paid work even in the absence of a direct cash expense. Both cases with interruption fail the combined test. The two directions exclude interruption and expense respectively. Neither condition alone suffices. -/
namespace Talmud.LostWorkAndTheCostOfReverence
open Catalog

def paragraph2 : List String := ["אמר", "מר", "יכול", "יהדרנו", "בממון", "ת\"ל", "תקום", "והדרת", "מה", "קימה", "שאין", "בה", "חסרון", "כיס", "אף", "הידור", "שאין", "בו", "חסרון", "כיס", "וקימה", "לית", "בה", "חסרון", "כיס", "מי", "לא", "עסקינן", "דקא", "נקיב", "מרגניתא", "אדהכי", "והכי", "קאים", "מקמיה", "ובטיל", "ממלאכתו"]
def paragraph3 : List String := ["אלא", "אקיש", "קימה", "להידור", "מה", "הידור", "שאין", "בו", "ביטול", "אף", "קימה", "שאין", "בה", "ביטול", "ואקיש", "נמי", "הידור", "לקימה", "מה", "קימה", "שאין", "בה", "חסרון", "כיס", "אף", "הידור", "שאין", "בו", "חסרון", "כיס", "מכאן", "אמרו", "אין", "בעלי", "אומניות", "רשאין", "לעמוד", "מפני", "תלמידי", "חכמים", "בשעה", "שעוסקין", "במלאכתם"]

def words : List String := paragraph2 ++ paragraph3
abbrev within138 (expense interrupted : Bool) := !expense && !interrupted

theorem textualCase (e : Bool) :
    ((words.drop 20).take 5 = ["וקימה", "לית", "בה", "חסרון", "כיס"] ∧
     (words.drop 28).take 3 = ["דקא", "נקיב", "מרגניתא"] ∧
     (words.drop 35).take 2 = ["ובטיל", "ממלאכתו"]) ∧
    (within138 e true = false ∧ within138 false false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e i : Bool) :
    ((words.drop 41).take 10 = ["מה", "הידור", "שאין", "בו", "ביטול", "אף", "קימה", "שאין", "בה", "ביטול"] ∧
     (words.drop 55).take 12 = ["מה", "קימה", "שאין", "בה", "חסרון", "כיס", "אף", "הידור", "שאין", "בו", "חסרון", "כיס"]) ∧
    (within138 e i = true ↔ e = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.LostWorkAndTheCostOfReverence
