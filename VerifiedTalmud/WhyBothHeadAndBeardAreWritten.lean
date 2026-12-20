import VerifiedTalmud.Catalog
import VerifiedTalmud.AProhibitionWithTwoConditions
/-! 58b:1–2, 58b:3–4, 58b:5–6, 58b:7–8, 58b:9. Model the stated objection by requiring a prohibition of general scope. Even if no further obstacle is present, a rule applying only to a particular class fails this comparison. Assign the head clause to the nazirite case and the beard clause to the priest. Neither assignment fills both roles alone under this reading. Reuse the three instruments from 40b. Cutting and destruction coincide positively only for a razor. Each other instrument fails a different condition. Use one flag for the case of a prohibition alone and one for a prohibition with an accompanying commandment. With only one secured, one cannot infer joint coverage. In one direction the nazirite’s undertaking is open to release by petition. In the other direction the priest’s prohibition has limited scope. Compare when each objection alone suffices. -/
namespace Talmud.WhyBothHeadAndBeardAreWritten
open Catalog

def paragraph1 : List String := ["דלא", "אתי", "עשה", "ודחי", "את", "ל\"ת", "ועשה", "לילף", "מכהן", "דדחי"]
def paragraph2 : List String := ["אלא", "מכהן", "לא", "ילפינן", "מה", "לכהן", "שכן", "לאו", "שאינו", "שוה", "בכל", "נזיר", "מכהן", "נמי", "לא", "יליף", "שכן", "לאו", "שאינו", "שוה", "בכל"]
def paragraph3 : List String := ["ומאן", "דמוקים", "להאי", "ראשו", "בנזיר", "למה", "לי", "זקנו"]
def paragraph4 : List String := ["מיבעי", "ליה", "לכדתניא", "זקנו", "מה", "ת\"ל", "לפי", "שנאמר", "ופאת", "זקנם", "לא", "יגלחו", "יכול", "אף", "כהן", "מצורע", "כן", "ת\"ל", "זקנו"]
def paragraph5 : List String := ["ומנלן", "דבתער", "דתניא", "ופאת", "זקנם", "לא", "יגלחו", "יכול", "אף", "גילחו", "במספרים", "יהא", "חייב", "ת\"ל", "ולא", "תשחית", "אי", "לא", "תשחית", "יכול", "ליקטן", "במלקט", "וברהיטני", "חייב"]
def paragraph6 : List String := ["ת\"ל", "ופאת", "זקנם", "לא", "יגלחו", "איזו", "גילוח", "שיש", "בו", "השחתה", "הוי", "אומר", "זה", "תער"]
def paragraph7 : List String := ["ומאן", "דמפיק", "ליה", "להאי", "ראשו", "ללאו", "גרידא", "למה", "לי", "למיכתב", "ראשו", "ולמה", "לי", "למיכתב", "זקנו"]
def paragraph8 : List String := ["משמע", "למידחי", "לאו", "גרידא", "ומשמע", "למידחי", "ל\"ת", "ועשה", "הילכך", "שקול", "הוא", "ויבואו", "שניהן"]
def paragraph9 : List String := ["כהן", "מנזיר", "לא", "יליף", "שכן", "ישנו", "בשאלה", "נזיר", "מכהן", "לא", "יליף", "שכן", "לאו", "שאינו", "שוה", "בכל", "ובעלמא", "לא", "ילפינן", "מינייהו", "משום", "דאיכא", "למיפרך", "כדאמרן:"]
def context58ap11 : List String := ["דתניא", "זקנו", "מה", "ת\"ל", "לפי", "שנא'", "(ויקרא", "כא,", "ה)", "ופאת", "זקנם", "לא", "יגלחו", "יכול", "אף", "כהן", "מצורע", "כן", "ת\"ל", "זקנו"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

open AProhibitionWithTwoConditions
def transferable (special removable : Bool) := !special && !removable
def canAssign (head beard : Bool) := head && beard

theorem priest (r : Bool) :
    ((words.drop 7).take 3 = ["לילף", "מכהן", "דדחי"] ∧
     (words.drop 16).take 5 = ["שכן", "לאו", "שאינו", "שוה", "בכל"]) ∧
    (transferable true r = false ∧ transferable false false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem separateTexts (b : Bool) :
    ((context58ap11.drop 13).take 7 = ["יכול", "אף", "כהן", "מצורע", "כן", "ת\"ל", "זקנו"] ∧
     (words.drop 31).take 8 = ["ומאן", "דמוקים", "להאי", "ראשו", "בנזיר", "למה", "לי", "זקנו"] ∧
     (words.drop 51).take 7 = ["יכול", "אף", "כהן", "מצורע", "כן", "ת\"ל", "זקנו"]) ∧
    (canAssign true b ≠ canAssign false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem implement (t : Tool) :
    ((words.drop 67).take 4 = ["גילחו", "במספרים", "יהא", "חייב"] ∧
     (words.drop 87).take 9 = ["איזו", "גילוח", "שיש", "בו", "השחתה", "הוי", "אומר", "זה", "תער"]) ∧
    ((both t = true ↔ t = .razor) ∧ (cuts t ≠ destroys t ↔ t ≠ .razor)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem ambiguity (s d : Bool) :
    ((words.drop 103).take 8 = ["למה", "לי", "למיכתב", "ראשו", "ולמה", "לי", "למיכתב", "זקנו"] ∧
     (words.drop 119).take 5 = ["הילכך", "שקול", "הוא", "ויבואו", "שניהן"]) ∧
    (s ≠ d → canAssign s d = false ∧ canAssign d s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem objections (s r : Bool) :
    ((words.drop 124).take 7 = ["כהן", "מנזיר", "לא", "יליף", "שכן", "ישנו", "בשאלה"] ∧
     (words.drop 135).take 5 = ["שכן", "לאו", "שאינו", "שוה", "בכל"]) ∧
    (transferable s false ≠ transferable false r ↔ s ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.WhyBothHeadAndBeardAreWritten
