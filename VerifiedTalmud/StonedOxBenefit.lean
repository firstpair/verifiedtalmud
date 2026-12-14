import VerifiedTalmud.Catalog
/-! 22b:5–6. The flags mark eating and other benefit. The verse forbids eating even after proper slaughter. As one says that a man has gone out clear of his property, so the owner has no benefit from the ox at all. -/
namespace Talmud.StonedOxBenefit
open Catalog

def paragraph5 : List String := ["והרי", "שור", "הנסקל", "דרחמנא", "אמר", "(שמות", "כא,", "כח)", "לא", "יאכל", "את", "בשרו", "ותניא", "ממשמע", "שנאמר", "(שמות", "כא,", "כח)", "סקול", "יסקל", "השור", "איני", "יודע", "שהיא", "נבלה", "ונבלה", "אסורה", "באכילה", "ומה", "ת\"ל", "לא", "יאכל", "מגיד", "לך", "הכתוב", "שאם", "שחטו", "לאחר", "שנגמר", "(את)", "דינו", "אסור"]
def paragraph6 : List String := ["אין", "לי", "אלא", "באכילה", "בהנאה", "מנין", "ת\"ל", "(שמות", "כא,", "כח)", "ובעל", "השור", "נקי", "מאי", "משמע", "שמעון", "בן", "זומא", "אומר", "כאדם", "שאומר", "לחבירו", "יצא", "פלוני", "נקי", "מנכסיו", "ואין", "לו", "בהם", "הנאה", "של", "כלום"]

def words : List String := paragraph5 ++ paragraph6
abbrev prohibited (eating benefit : Bool) := eating || benefit

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 57).take 3 = ["שמעון", "בן", "זומא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 35).take 4 = ["שאם", "שחטו", "לאחר", "שנגמר"] ∧
     (words.drop 40).take 2 = ["דינו", "אסור"]) ∧
    (prohibited true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e b : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 64).take 10 = ["יצא", "פלוני", "נקי", "מנכסיו", "ואין", "לו", "בהם", "הנאה", "של", "כלום"]) ∧
    (prohibited false true = true ∧ (prohibited e b = false ↔ e = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

end Talmud.StonedOxBenefit
