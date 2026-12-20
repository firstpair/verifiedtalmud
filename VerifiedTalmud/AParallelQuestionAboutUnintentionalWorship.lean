import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreeProofsForAbaye
import VerifiedTalmud.TheMistakeAndTheNumberOfOfferings
/-! 72b:5. Reuse the classifications from Sanhedrin for the synagogue and statue examples. Neither supplies the intermediate status sought in the latter clause. Use the same extended test as Sanhedrin 62b. Abaye counts this motive and Rava does not. The separate question Rava put to Rav Naḥman also rules out an unqualified zero in its two alternatives. -/
namespace Talmud.AParallelQuestionAboutUnintentionalWorship
open Catalog

def words : List String := ["במאי", "אוקימתא", "בע\"ז", "אימא", "סיפא", "חומר", "בשאר", "מצות", "שבשאר", "מצות", "שגג", "בלא", "מתכוין", "חייב", "מה", "שאין", "כן", "בשבת", "האי", "שגג", "בלא", "מתכוין", "דע\"ז", "היכי", "דמי", "אילימא", "כסבור", "בית", "הכנסת", "הוא", "והשתחוה", "לה", "הרי", "לבו", "לשמים", "ואלא", "דחזי", "אנדרטא", "וסגיד", "לה", "היכי", "דמי", "אי", "דקבלה", "עליה", "באלוה", "מזיד", "הוא", "ואי", "דלא", "קבלה", "עליה", "באלוה", "לאו", "כלום", "הוא"]
def context72bp4 : List String := ["לעולם", "דעבד", "קצירה", "וטחינה", "ומאי", "מה", "שאין", "כן", "בשאר", "מצות", "אע\"ז", "וכדרבי", "אמי", "דא\"ר", "אמי", "זיבח", "וקיטר", "וניסך", "בהעלמה", "אחת", "אינו", "חייב", "אלא", "אחת"]
def context72bp6 : List String := ["אלא", "מאהבה", "ומיראה", "הניחא", "לאביי", "דאמר", "חייב", "אלא", "לרבא", "דאמר", "פטור", "מאי", "איכא", "למימר", "אלא", "באומר", "מותר", "משא\"כ", "בשבת", "דפטור", "לגמרי"]
def context72bp7 : List String := ["ע\"כ", "לא", "בעא", "מיני'", "רבא", "מרב", "נחמן", "אלא", "אי", "לחיובי", "חדא", "אי", "לחיובי", "תרתי", "אבל", "מפטרי", "לגמרי", "לא"]


open ThreeProofsForAbaye TheMistakeAndTheNumberOfOfferings

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context72bp4.drop 11).take 2 = ["וכדרבי", "אמי"]) else
  if p = «abaye» then decide ((context72bp6.drop 4).take 3 = ["לאביי", "דאמר", "חייב"]) else
  if p = «rava» then decide ((context72bp6.drop 8).take 3 = ["לרבא", "דאמר", "פטור"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context72bp7.drop 5).take 2 = ["מרב", "נחמן"]) else
  false

theorem stillNoMiddle (h a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 5 = ["במאי", "אוקימתא", "בע\"ז", "אימא", "סיפא"] ∧
     (words.drop 32).take 3 = ["הרי", "לבו", "לשמים"] ∧
     (words.drop 46).take 10 = ["מזיד", "הוא", "ואי", "דלא", "קבלה", "עליה", "באלוה", "לאו", "כלום", "הוא"]) ∧
    (status h a ≠ 1 ∧ (status h a = 0 ↔ h = true ∨ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem whereDisagreementMatters (h a m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context72bp7.drop 14).take 4 = ["אבל", "מפטרי", "לגמרי", "לא"] ∧
     (words.drop 18).take 7 = ["האי", "שגג", "בלא", "מתכוין", "דע\"ז", "היכי", "דמי"]) ∧
    ((expanded h a m true = 1 ↔ h = false ∧ a = false ∧ m = true) ∧ expanded h a m false ≠ 1 ∧ (if h then 1 else 2 : Nat) > 0) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> cases m <;> decide

end Talmud.AParallelQuestionAboutUnintentionalWorship
