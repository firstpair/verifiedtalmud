import VerifiedTalmud.Catalog
/-! 33a:1–2. Each flag means refraining from answering while before that king. The speaker transfers restraint from the mortal king to the eternal King. Take the refusal to answer before the mortal king as granted. The official’s subsequent reconciliation is narrated separately. -/
namespace Talmud.ThePiousMansArgumentBeforeTheOfficial
open Catalog

def paragraph1 : List String := ["מחזיר", "לו", "א\"ל", "לאו", "ואם", "היית", "מחזיר", "לו", "מה", "היו", "עושים", "לך", "א\"ל", "היו", "חותכים", "את", "ראשי", "בסייף", "א\"ל", "והלא", "דברים", "ק\"ו", "ומה", "אתה", "שהיית", "עומד", "לפני", "מלך", "בשר", "ודם", "שהיום", "כאן", "ומחר", "בקבר", "כך", "אני", "שהייתי", "עומד", "לפני", "מלך", "מלכי", "המלכים", "הקב\"ה", "שהוא", "חי", "וקיים", "לעד", "ולעולמי", "עולמים", "על", "אחת", "כמה", "וכמה"]
def paragraph2 : List String := ["מיד", "נתפייס", "אותו", "השר", "ונפטר", "אותו", "חסיד", "לביתו", "לשלום:"]

def words : List String := paragraph1 ++ paragraph2
abbrev respect78 (mortal eternal : Bool) := !mortal || eternal

theorem textualCase (m e : Bool) :
    ((words.drop 19).take 3 = ["והלא", "דברים", "ק\"ו"] ∧
     (words.drop 27).take 3 = ["מלך", "בשר", "ודם"] ∧
     (words.drop 39).take 3 = ["מלך", "מלכי", "המלכים"]) ∧
    (respect78 m e = false ↔ m = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 2).take 2 = ["א\"ל", "לאו"] ∧
     (words.drop 43).take 10 = ["שהוא", "חי", "וקיים", "לעד", "ולעולמי", "עולמים", "על", "אחת", "כמה", "וכמה"] ∧
     (words.drop 53).take 4 = ["מיד", "נתפייס", "אותו", "השר"]) ∧
    (respect78 true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThePiousMansArgumentBeforeTheOfficial
