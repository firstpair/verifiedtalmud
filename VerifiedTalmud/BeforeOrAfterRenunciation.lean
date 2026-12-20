import VerifiedTalmud.Catalog
/-! 43b:1–2, 43b:6. Use Rabbi Abba’s proposed answer to his objection about Rabbi Yosei. Restrict the speaker’s intention to things he has yet to renounce. Compare with counting every unacquired item, before Rava’s later explanation. Model the initial field clause by days fully elapsed, before considering declarations of limited duration or an intervening acquisition. -/
namespace Talmud.BeforeOrAfterRenunciation
open Catalog

def paragraph1 : List String := ["אבל", "אם", "היה", "הפקירו", "קודם", "לנדרו", "הרי", "זה", "מותר", "ואי", "אמרת", "עד", "דאתי", "לרשות", "זוכה", "מה", "לי", "נדרו", "קודם", "להפקירו", "מה", "לי", "הפקירו", "קודם", "לנדרו"]
def paragraph2 : List String := ["הוא", "מותיב", "לה", "והוא", "משני", "לה", "כל", "הנודר", "אין", "דעתו", "על", "מה", "שהפקיר"]
def paragraph6 : List String := ["תניא", "המפקיר", "את", "שדהו", "כל", "שלשה", "ימים", "יכול", "לחזור", "בו", "מכאן", "ואילך", "אין", "יכול", "לחזור", "בו"]
def context43ap8 : List String := ["מתיב", "ר'", "אבא", "והלה", "נוטל", "ואוכל", "ורבי", "יוסי", "אוסר", "א\"ר", "יוסי", "אימתי", "בזמן", "שנדרו", "קודם", "להפקירו"]
def context43ap7 : List String := ["גמ׳", "אמר", "ר'", "יוחנן", "מ\"ט", "דר'", "יוסי", "קסבר", "הפקר", "כמתנה", "מה", "מתנה", "עד", "דאתיא", "מרשות", "נותן", "לרשות", "מקבל", "אף", "הפקר", "עד", "דאתי", "לרשות", "זוכה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6

def vowReaches (renounced acquiredByThen : Bool) := !acquiredByThen && !renounced
def retractable (elapsed : Nat) : Prop := elapsed < 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((context43ap8.drop 0).take 3 = ["מתיב", "ר'", "אבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context43ap8.drop 6).take 3 = ["ורבי", "יוסי", "אוסר"]) else
  false

theorem scope (r a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context43ap7.drop 18).take 6 = ["אף", "הפקר", "עד", "דאתי", "לרשות", "זוכה"] ∧
     (words.drop 15).take 10 = ["מה", "לי", "נדרו", "קודם", "להפקירו", "מה", "לי", "הפקירו", "קודם", "לנדרו"] ∧
     (words.drop 31).take 7 = ["כל", "הנודר", "אין", "דעתו", "על", "מה", "שהפקיר"]) ∧
    (vowReaches r a ≠ (!a) ↔ r = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem limit (n : Nat) :
    ((words.drop 42).take 12 = ["כל", "שלשה", "ימים", "יכול", "לחזור", "בו", "מכאן", "ואילך", "אין", "יכול", "לחזור", "בו"]) ∧
    ((retractable n ∧ ¬ retractable (n + 1)) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold retractable
  omega

end Talmud.BeforeOrAfterRenunciation
