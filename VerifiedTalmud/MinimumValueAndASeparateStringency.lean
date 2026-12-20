import VerifiedTalmud.Catalog
/-! 10b:16, 10b:20. Measure in quarter-perutot. Rava’s second step halves the previous one-and-a-half-peruta result by using a thirty-second in place of a sixteenth. The stated propriety floor then raises three quarters to four. For otherwise qualifying acts compare whether any offering is due, setting aside its type. The continuation puts the intentional case with the inadvertent one for the espoused maidservant. -/
namespace Talmud.MinimumValueAndASeparateStringency
open Catalog

def paragraph16 : List String := ["א\"ה", "(נכי)", "ריבעא", "דפרוטה", "הוי", "ה\"נ", "אלא", "דלאו", "אורח", "ארעא", "לאיתויי", "פחות", "מפרוטה", "למקום:"]
def paragraph20 : List String := ["זו", "חומר", "החמיר", "בשפחה"]
def context10bp15 : List String := ["אמר", "רבא", "כולה", "מילתא", "מיולדת", "יליף", "וה\"ק", "מדחס", "רחמנא", "עליה", "דדלות", "למיהוי", "חד", "מתלתין", "ותרין", "בעשירות", "ומאי", "היא", "יולדת", "הכי", "חס", "רחמנא", "עליה", "דדלי", "דלות", "למיהוי", "חד", "מן", "תלתין", "ותרין", "בדלות"]
def context10bp14 : List String := ["תנא", "מיולדת", "יליף", "דמתיא", "פרידה", "אחת", "תחת", "כבש", "דהוי", "חד", "מתלתין", "ותרין", "דכבש", "ועד", "כאן", "דלי", "דלות", "כמה", "הוי", "חד", "משית", "עשר", "בדלות", "דמהיכא", "יליף", "מכבש", "ואיל", "עד", "כאן", "פרוטה", "ופלגא", "הוי"]
def context10bp17 : List String := ["מתני׳", "מה", "בין", "שפחה", "לבין", "כל", "העריות", "שלא", "שוותה", "להן", "לא", "בעונש", "ולא", "בקרבן", "שכל", "העריות", "בחטאת", "ושפחה", "באשם", "כל", "העריות", "בנקבה", "ושפחה", "בזכר"]
def context11ap1 : List String := ["שעשה", "בה", "את", "המזיד", "כשוגג"]
def words : List String := paragraph16 ++ paragraph20

def presented (quarters : Nat) := max 4 quarters
def offering (special intentional : Bool) := special || !intentional

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context10bp15.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem floor (q : Nat) :
    (inPassage «rava» = true ∧
     (context10bp15.drop 26).take 5 = ["חד", "מן", "תלתין", "ותרין", "בדלות"] ∧
     (context10bp14.drop 29).take 3 = ["פרוטה", "ופלגא", "הוי"] ∧
     (words.drop 2).take 12 = ["ריבעא", "דפרוטה", "הוי", "ה\"נ", "אלא", "דלאו", "אורח", "ארעא", "לאיתויי", "פחות", "מפרוטה", "למקום:"]) ∧
    (6 = 2 * 3 ∧ presented 3 = 4 ∧ (presented q ≠ q ↔ q < 4)) := by
  refine ⟨by decide, ?_⟩
  unfold presented
  omega

theorem intent (i : Bool) :
    ((context10bp17.drop 14).take 5 = ["שכל", "העריות", "בחטאת", "ושפחה", "באשם"] ∧
     (context11ap1.drop 0).take 5 = ["שעשה", "בה", "את", "המזיד", "כשוגג"] ∧
     (words.drop 14).take 4 = ["זו", "חומר", "החמיר", "בשפחה"]) ∧
    (offering true i ≠ offering false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MinimumValueAndASeparateStringency
