import VerifiedTalmud.Catalog
/-! 61b:14, 61b:17, 61b:24–25. Read the two clauses as increasing in scope. Actual worship supplies the first case. The second adds expressed assent even in the absence of the act. The three cues point to worship, prostration in the Haman argument, and the anointed priest in the teaching of Rabbi Yehuda HaNasi. Count positions 18, 20 and 22 in the aligned text. They occur in order with one intervening paragraph each. Code no such liability as zero, an inadvertent act as one and deliberate acceptance as two. Mistaking the place for a synagogue and the two ordinary possibilities for an image leave no middle case. -/
namespace Talmud.ThreeProofsForAbaye
open Catalog

def paragraph14 : List String := ["רבינא", "אמר", "לא", "זו", "אף", "זו", "קתני"]
def paragraph17 : List String := ["סימן", "עב\"ד", "ישתחו\"ה", "למשי\"ח:"]
def paragraph24 : List String := ["האי", "שגגת", "מעשה", "דעבודת", "כוכבים", "ה\"ד", "אי", "קסבר", "בית", "הכנסת", "הוא", "והשתחוה", "לו", "הרי", "לבו", "לשמים", "אלא", "דחזא", "אנדרטא", "והשתחוה", "לו"]
def paragraph25 : List String := ["אי", "קבליה", "עליה", "באלוה", "מזיד", "הוא"]
def context61bp9 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דכתיב", "לא", "תאבה", "לו", "ולא", "תשמע", "אליו", "הא", "אבה", "ושמע", "חייב"]
def context61bp18 : List String := ["ואמר", "אביי", "מנא", "אמינא", "לה", "דתנן", "העובד", "עבודת", "כוכבים", "אחד", "העובד", "כו'", "מאי", "לאו", "אחד", "העובד", "מאהבה", "ומיראה"]
def context61bp20 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "(שמות", "כ,", "ד)", "לא", "תשתחוה", "להם", "להם", "אי", "אתה", "משתחוה", "אבל", "אתה", "משתחוה", "לאדם", "כמותך", "יכול", "אפילו", "נעבד", "כהמן", "ת\"ל", "(שמות", "כ,", "ד)", "ולא", "תעבדם", "והא", "המן", "מיראה", "הוה", "נעבד"]
def context61bp22 : List String := ["ואמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "כהן", "משיח", "בעבודת", "כוכבים", "רבי", "אומר", "בשגגת", "מעשה", "וחכמים", "אומרים", "בהעלם", "דבר"]
def context62ap1 : List String := ["ואי", "לא", "קבליה", "עליה", "באלוה", "לא", "כלום", "הוא", "אלא", "לאו", "מאהבה", "ומיראה"]
def words : List String := paragraph14 ++ paragraph17 ++ paragraph24 ++ paragraph25

def covered (didAct assented : Bool) := didAct || assented
def status (heaven accepts : Bool) : Nat :=
  if heaven then 0 else if accepts then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «abaye» then decide ((context61bp18.drop 0).take 2 = ["ואמר", "אביי"]) else
  if p = «haman» then decide ((context61bp20.drop 24).take 1 = ["כהמן"]) else
  if p = «rabi» then decide ((context61bp22.drop 10).take 4 = ["רבי", "אומר", "בשגגת", "מעשה"]) else
  false

theorem escalation (d a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context61bp9.drop 12).take 4 = ["הא", "אבה", "ושמע", "חייב"] ∧
     (words.drop 2).take 5 = ["לא", "זו", "אף", "זו", "קתני"]) ∧
    (covered d a ≠ d ↔ d = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem order :
    (inPassage «abaye» = true ∧
     inPassage «haman» = true ∧
     inPassage «rabi» = true ∧
     (context61bp18.drop 14).take 4 = ["אחד", "העובד", "מאהבה", "ומיראה"] ∧
     (context61bp20.drop 29).take 2 = ["ולא", "תעבדם"] ∧
     (context61bp22.drop 6).take 4 = ["כהן", "משיח", "בעבודת", "כוכבים"] ∧
     (words.drop 7).take 4 = ["סימן", "עב\"ד", "ישתחו\"ה", "למשי\"ח:"]) ∧
    ([18,20,22] = (List.range 3).map (fun i => 18+2*i)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem missingMiddle (h a : Bool) :
    (inPassage «abaye» = true ∧
     (context62ap1.drop 0).take 8 = ["ואי", "לא", "קבליה", "עליה", "באלוה", "לא", "כלום", "הוא"] ∧
     (words.drop 17).take 10 = ["אי", "קסבר", "בית", "הכנסת", "הוא", "והשתחוה", "לו", "הרי", "לבו", "לשמים"] ∧
     (words.drop 32).take 6 = ["אי", "קבליה", "עליה", "באלוה", "מזיד", "הוא"]) ∧
    (status h a ≠ 1 ∧ (status h a = 2 ↔ h = false ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.ThreeProofsForAbaye
